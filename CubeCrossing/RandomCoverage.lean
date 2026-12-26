import CubeCrossing.Avoidance
import CubeCrossing.CoverageRate
import CubeCrossing.FaceCandidates
import CubeCrossing.Independent
import CubeCrossing.Orderings
import CubeCrossing.Uniform

/-! # Simultaneous face-center coverage in the two sampling models -/

namespace CubeCrossing.RandomHull
noncomputable section
open Cone Real Filter Topology

variable {n k m : ℕ}

/-- Only the cost of missing a prescribed set depends on the sampling law. -/
private theorem coverage_from_misses {Ω : Type} (P : (Ω → Prop) → ℝ)
    (sample : Ω → Finset (Point n)) {μ : ℝ} (hμ : 0 ≤ μ)
    (union : ∀ {E : Ω → Prop} (F : Candidate n k → Ω → Prop),
      (∀ ω, E ω → ∃ q, F q ω) → ∀ {b : ℝ}, (∀ q, P (F q) ≤ b) →
      P E ≤ Fintype.card (Candidate n k) * b)
    (avoid : ∀ D : Finset (Vertex n), P (fun ω => ∀ v ∈ D, v.val ∉ sample ω) ≤
      exp (-(μ * D.card / 2^n))) :
    P (fun ω => ¬ Centers (sample ω : Set (Point n)) k) ≤ failureBound n k μ := by
  let F (q : Candidate n k) (ω : Ω) := ∀ v ∈ forbidden q, v.val ∉ sample ω
  have bound (q : Candidate n k) :
      P (F q) ≤ exp (-(μ * 2^k / (2 * 2^n))) := by
    refine (avoid (forbidden q)).trans (exp_le_exp.mpr (neg_le_neg ?_))
    have hs : (2:ℝ)^k ≤ 2 * (forbidden q).card := by exact_mod_cast forbidden_size q
    rw [← div_div, mul_div_assoc μ (2^k)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        (by rwa [mul_comm])) hμ) (by positivity)
  refine (union F (fun _ h => obstruction h) bound).trans ?_
  unfold failureBound
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast candidate_card n k) (exp_pos _).le

/-- Uniform random ordering, first m positions, including m = 0 and m = 2^n. -/
theorem prefix_failure (k : ℕ) (hm : m ≤ 2^n) :
    chance (fun σ : Orderings n => ¬ Centers (prefixSet σ m : Set (Point n)) k) ≤
      failureBound n k m := by
  refine coverage_from_misses chance (fun σ : Orderings n => prefixSet σ m)
    (Nat.cast_nonneg m) (fun F h _ hb => chance_union F h hb) ?_
  intro D
  have h := avoid_bound (vertex_card n) (by positivity) hm D
  push_cast at h
  refine (chance_mono (F := fun σ : Orderings n => ∀ i : Fin (2^n),
      i.val < m → σ i ∉ D) ?_).trans ?_
  · intro σ ha i hi hD
    exact ha _ hD (mem_prefixSet.mpr ⟨i,hi,rfl⟩)
  rw [chance, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]
  exact h

/-- Binary selections under independent inclusion. -/
def selected (ω : Vertex n → Bool) : Finset (Point n) :=
  (Finset.univ.filter (fun v => ω v = true)).image Subtype.val

/-- Independent inclusion with mean sample size p times the number of vertices. -/
theorem independent_failure (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    independent p (fun ω : Vertex n → Bool => ¬ Centers (selected ω : Set (Point n)) k) ≤
      failureBound n k (p * 2^n) := by
  refine coverage_from_misses (independent p) selected (by positivity)
    (fun F h _ hb => independent_union hp hp' F h hb) ?_
  intro D
  have he : (fun ω : Vertex n → Bool => ∀ v ∈ D, v.val ∉ selected ω) =
      (fun ω => ∀ v ∈ D, ω v = false) := by
    funext ω
    have mem (v : Vertex n) : v.val ∈ selected ω ↔ ω v = true := by
      constructor
      · intro hv
        obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hv
        exact (show u = v from Subtype.ext he) ▸ (Finset.mem_filter.mp hu).2
      · intro hv
        exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
    simp [mem]
  rw [he, show p * 2^n * D.card / (2:ℝ)^n = p * D.card by field_simp]
  exact independent_avoid hp hp' D

/-- At m₀ every k₀-face center is in the convex hull. -/
def Initial (σ : Orderings n) : Prop :=
  Centers (prefixSet σ (firstRank n) : Set (Point n)) (cutoff n)

theorem initial_coverage (hn : 4096 ≤ n) :
    1 - exp (-((n:ℝ)^3/4)) ≤ chance (@Initial n) := by
  have h : chance (fun σ : Orderings n => ¬ Initial σ) ≤ exp (-((n:ℝ)^3/4)) :=
    (prefix_failure (cutoff n) (firstRank_valid hn)).trans (initial_rate hn)
  rw [chance_compl] at h
  linarith

/-- Any event with the same finite lower bound eventually has probability tending to one. -/
theorem high_probability {E : ∀ n, Orderings n → Prop}
    (h : ∀ᶠ n : ℕ in atTop, 1 - exp (-((n:ℝ)^3/4)) ≤ chance (E n)) :
    Tendsto (fun n => chance (E n)) atTop (𝓝 1) := by
  have hc : Tendsto (fun n : ℕ => (n:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => exp (-((n:ℝ)^3/4))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hc.atTop_div_const (by norm_num : (0:ℝ) < 4)))
  have lo := he.const_sub 1
  rw [sub_zero] at lo
  exact lo.squeeze' tendsto_const_nhds h (Eventually.of_forall fun n => chance_le_one (E n))

/-- Coverage persists for all subsequent ranks and all larger face dimensions. -/
def Sustained (σ : Orderings n) : Prop :=
  ∀ m, firstRank n ≤ m → m ≤ 2^n → Covered (prefixSet σ m : Set (Point n)) (cutoff n)

theorem sustained_coverage (hn : 4096 ≤ n) :
    1 - exp (-((n:ℝ)^3/4)) ≤ chance (@Sustained n) := by
  apply (initial_coverage hn).trans
  exact chance_mono fun _ h m hm hm' =>
    ((prefix_growth (firstRank_valid hn) h).prefix m hm hm').2.2

theorem simultaneous_coverage :
    Tendsto (fun n => chance (@Sustained n)) atTop (𝓝 1) :=
  high_probability (E := @Sustained)
    ((eventually_ge_atTop (4096 : ℕ)).mono fun n hn => sustained_coverage (n := n) hn)

end
end CubeCrossing.RandomHull
