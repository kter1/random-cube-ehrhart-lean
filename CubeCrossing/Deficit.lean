import CubeCrossing.Divide
import CubeCrossing.LossBounds

/-! # The coefficient estimates (5)–(7) from covered face centers

No reciprocity or monotonicity hypotheses are needed. We count the missing
points by the half-open cells and reverse the heights of their atoms.
-/

namespace CubeCrossing
noncomputable section
open Polynomial Eulerian Cone

variable {n k : ℕ} {B : Finset (Point n)}

/-- The coefficientwise deficit relative to the unit cube. -/
def deficit (B : Finset (Point n)) : ℝ[X] := A n - realPoly (numerator B)

/-- The counted numerator gives the entire generating function at 0 < z < 1. -/
theorem covered_series (hb : ∀ w ∈ B, Binary w) (hc : Covered (B : Set (Point n)) k)
    (hk : k < n) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun m : ℕ => (lattice B m : ℝ) * z^m)
      ((realPoly (numerator B)).eval z / (1-z)^(n+1)) := by
  obtain ⟨c⟩ := codes_exist hb hc hk
  have hn : 1 ≤ n := by omega
  have h := (cube_series hn hz hz').sub (enumerator_hasSum n c.deg hz hz')
  rw [identify c.deg hn c.lt B (c.count hb), eval_sub, ← sub_div, sub_sub_cancel] at h
  apply h.congr_fun
  intro m
  rw [c.count hb]
  ring

/-- Explicit forms of (5), (6), (7), plus the structural consequences
used in the grid argument. The reversed deficit uses exponent n-1, the degree of the numerator. -/
structure DeficitBounds (B : Finset (Point n)) : Prop where
  monic : (numerator B).Monic
  degree : (numerator B).natDegree = n-1
  nonneg : ∀ i, 0 ≤ (deficit B).coeff i
  coarse : ∀ z : ℝ, 0 < z → z ≤ 1 →
    max ((deficit B).eval z - (deficit B).coeff 1 * z)
      (z^(n-1) * (deficit B).eval (1/z)) ≤ (98/100:ℝ)^n * (A n).eval z
  fine : ∀ z : ℝ, 1/(n:ℝ) ≤ z → z ≤ 1 →
    max ((deficit B).eval z) (z^(n-1) * (deficit B).eval (1/z)) ≤
      (62/100:ℝ)^n * (A n).eval z
  relative : ∀ i : ℕ, 2 ≤ i → i < n →
    0 ≤ 1 - (realPoly (numerator B)).coeff i / (A n).coeff i ∧
    1 - (realPoly (numerator B)).coeff i / (A n).coeff i ≤ (n:ℝ) * (98/100:ℝ)^n
  grid : Deficits (realPoly (numerator B)) n (1/100) ((n:ℝ)/4000)

private theorem degree_monic (hn : 1 ≤ n) (c : Codes B)
    (he : enumerator c.deg = deficit B) (ht : (enumerator c.deg).coeff (n-1) = 0) :
    (numerator B).Monic ∧ (numerator B).natDegree = n-1 := by
  have hl : (numerator B).natDegree ≤ n-1 := by
    rw [← realPoly_degree]
    refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_)
    have h := enumerator_vanish c.lt (show n ≤ i by omega)
    rw [he, deficit, coeff_sub, A_coeff_vanish hn i (by omega), zero_sub, neg_eq_zero] at h
    exact h
  have hu : (numerator B).coeff (n-1) = 1 := by
    have h := coeff_mirror hn (i := 0) (by omega)
    rw [Nat.sub_zero, A_coeff_zero] at h
    rw [he, deficit, coeff_sub, h, sub_eq_zero, realPoly, coeff_map] at ht
    change 1 = (((numerator B).coeff (n-1) : ℤ) : ℝ) at ht
    exact_mod_cast ht.symm
  have hd := hl.antisymm (le_natDegree_of_ne_zero (hu.trans_ne one_ne_zero))
  exact ⟨show (numerator B).coeff (numerator B).natDegree = 1 from hd.symm ▸ hu, hd⟩

/-- Estimates (5)–(7) for a binary hull. The cutoff may be any
integer at most 0.22 n. There is no sample size condition. -/
theorem covered_deficits (hn : 1000000 ≤ n) (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) (hk : (k:ℝ) ≤ 11/50 * (n:ℝ)) :
    DeficitBounds B := by
  have hn' : 1 ≤ n := by omega
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hk' : k < n := by exact_mod_cast (show (k:ℝ) < n by linarith)
  obtain ⟨c⟩ := codes_exist hb hc hk'
  have he := identify c.deg hn' c.lt B (c.count hb)
  have he' : enumerator c.deg = deficit B := he
  obtain ⟨hm,hd⟩ := degree_monic hn' c he' (c.no_top hb hc hk hn)
  obtain ⟨h5,h6⟩ := c.bounds hb hc hk hn
  have rev (z : ℝ) (hz : 0 < z) :
      z^(n-1) * (deficit B).eval (1/z) = (enumerator (mirror n c.deg)).eval z := by
    rw [← he', mirror_eval c.deg c.lt (one_div_pos.mpr hz),
      one_div_one_div, ← mul_assoc, ← mul_pow, mul_one_div_cancel hz.ne', one_pow, one_mul]
  refine ⟨hm,hd,fun i => by rw [← he']; exact enum_nonneg _ _, ?_, ?_,
    fun _ hi hi' => coefficient_bound c.deg hn c.lt he h5 hi hi',
    extract c.deg hn c.lt he h5 h6⟩
  · intro z hz hz'
    rw [rev _ hz, ← he', max_le_iff]
    exact h5 z hz hz'
  · intro z hz hz'
    rw [rev _ (lt_of_lt_of_le (by positivity) hz), ← he', max_le_iff]
    exact h6 z ((one_div_le_one_div_of_le hn₀ (central_range hn)).trans hz) hz'

end
end CubeCrossing
