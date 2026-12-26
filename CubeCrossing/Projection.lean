import CubeCrossing.Cube
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Deterministic witnesses for a missed center

Select one nearest point for each candidate support before sampling.
A Carathéodory support of a global minimizer guarantees that the selected
point for that support also minimizes over the entire sample hull.
-/

namespace CubeCrossing.RandomHull
noncomputable section
open Finset

variable {n : ℕ}

def score (o y v : Point n) : ℝ := ∑ i, (v i - y i) * (y i - o i)

private def energy (o y : Point n) : ℝ := ∑ i, (y i - o i)^2

private theorem minimum (o : Point n) {T : Finset (Point n)} (ht : T.Nonempty) :
    ∃ y ∈ convexHull ℝ (T : Set (Point n)), IsMinOn (energy o) (convexHull ℝ (T : Set (Point n))) y := by
  obtain ⟨v,hv⟩ := ht
  apply (T.finite_toSet.isCompact_convexHull ℝ).exists_isMinOn
    ⟨v, subset_convexHull ℝ _ hv⟩
  exact (continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).sub continuous_const).pow 2)).continuousOn

def nearest (o : Point n) (T : Finset (Point n)) : Point n :=
  if h : T.Nonempty then (minimum o h).choose else o

private theorem nearest_spec (o : Point n) {T : Finset (Point n)} (ht : T.Nonempty) :
    nearest o T ∈ convexHull ℝ (T : Set (Point n)) ∧
      IsMinOn (energy o) (convexHull ℝ (T : Set (Point n))) (nearest o T) := by
  rw [nearest, dif_pos ht]
  exact (minimum o ht).choose_spec

private theorem segment_energy (o y v : Point n) (t : ℝ) :
    energy o ((1-t) • y + t • v) =
      energy o y + t * (2 * score o y v + t * energy y v) := by
  unfold energy score
  simp only [mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl (fun i _ => by ring)

private theorem score_nonneg {s : Set (Point n)} (hs : Convex ℝ s)
    {o y v : Point n} (hy : y ∈ s) (hv : v ∈ s) (hm : IsMinOn (energy o) s y) :
    0 ≤ score o y v := by
  by_contra! hn
  have hp : 0 < energy y v + 1 := add_pos_of_nonneg_of_pos
    (sum_nonneg (fun i _ => sq_nonneg _)) one_pos
  let t := min 1 (-score o y v / (energy y v + 1))
  have ht : 0 < t := lt_min one_pos (div_pos (neg_pos.mpr hn) hp)
  have h₁ : t ≤ 1 := min_le_left _ _
  have h₂ : t * (energy y v + 1) ≤ -score o y v := (le_div_iff₀ hp).mp (min_le_right _ _)
  have h := isMinOn_iff.mp hm _ (hs hy hv (sub_nonneg.mpr h₁) ht.le (sub_add_cancel _ _))
  rw [segment_energy, le_add_iff_nonneg_right] at h
  exact (mul_neg_of_pos_of_neg ht (by linarith only [h₂,hn,ht] :
      2 * score o y v + t * energy y v < 0)).not_ge h

/-- A support of size at most n+1 determines a separating half-space. -/
theorem witness {o : Point n} {B : Finset (Point n)}
    (hb : B.Nonempty) (h : o ∉ convexHull ℝ (B : Set (Point n))) :
    ∃ T : Finset (Point n), T ⊆ B ∧ T.Nonempty ∧ T.card ≤ n+1 ∧ nearest o T ≠ o ∧
      ∀ v ∈ B, 0 ≤ score o (nearest o T) v := by
  obtain ⟨y,hy,hm⟩ := minimum o hb
  rw [convexHull_eq_union] at hy
  simp only [exists_prop, Set.mem_iUnion] at hy
  obtain ⟨T,hT,hi,hy⟩ := hy
  have ht : T.Nonempty := by
    by_contra! he
    simp [he] at hy
  have hcard : T.card ≤ n+1 := by
    have hc := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [Point,Module.finrank_pi] using hc
  obtain ⟨hz,hm'⟩ := nearest_spec o ht
  have hz' := convexHull_mono (𝕜 := ℝ) hT hz
  refine ⟨T,hT,ht,hcard,fun he => h (he ▸ hz'),fun v hv => ?_⟩
  exact score_nonneg (convex_convexHull ℝ _) hz' (subset_convexHull ℝ _ hv)
    (isMinOn_iff.mpr fun x hx => (isMinOn_iff.mp hm' y hy).trans (isMinOn_iff.mp hm x hx))

/-- At least one vertex in each antipodal pair has strictly negative score. -/
theorem antipode_score {o y v w : Point n} (hne : y ≠ o)
    (hv : ∀ i, v i + w i = 2 * o i) : score o y v < 0 ∨ score o y w < 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hp : 0 < energy o y := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩
  have he : score o y v + score o y w = -2 * energy o y := by
    unfold score energy
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [show w i = 2 * o i - v i by linarith only [hv i]]
    ring
  by_contra! hn
  linarith only [hn.1, hn.2, he, hp]

end
end CubeCrossing.RandomHull
