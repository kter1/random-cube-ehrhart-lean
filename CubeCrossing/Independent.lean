import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Independent sampling of a finite population -/

namespace CubeCrossing.RandomHull
open Finset Real
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {p : ℝ}

/-- The probability of an event when each vertex is selected independently
with probability `p`. -/
noncomputable def independent (p : ℝ) (E : (α → Bool) → Prop) : ℝ :=
  ∑ ω, if E ω then ∏ v, (if ω v then p else 1 - p) else 0

/-- Factor the sum over configurations into one sum per vertex. -/
theorem independent_avoid_eq (p : ℝ) (D : Finset α) :
    independent p (fun ω => ∀ v ∈ D, ω v = false) = (1 - p)^D.card := by
  let w (v : α) (b : Bool) := if b then (if v ∈ D then 0 else p) else 1 - p
  calc
    _ = ∑ ω : α → Bool, ∏ v, w v (ω v) := by
      unfold independent
      refine sum_congr rfl fun ω _ => ?_
      by_cases ha : ∀ v ∈ D, ω v = false
      · rw [if_pos ha]
        refine prod_congr rfl fun v _ => ?_
        by_cases hv : v ∈ D
        · simp [w, ha v hv]
        · simp [w, hv]
      · rw [if_neg ha]
        push Not at ha
        obtain ⟨v, hv, hb⟩ := ha
        exact (prod_eq_zero (mem_univ v) (by simp [w, hv, hb])).symm
    _ = ∏ v, (if v ∈ D then 1 - p else 1) := by
      rw [← Fintype.prod_sum w]
      refine prod_congr rfl fun v _ => ?_
      rw [Fintype.sum_bool]
      by_cases hv : v ∈ D <;> simp [w, hv]
    _ = _ := by rw [Fintype.prod_extend_by_one D (fun _ => 1 - p), prod_const]

theorem independent_univ (p : ℝ) : independent p (fun _ : α → Bool => True) = 1 := by
  simpa using independent_avoid_eq p (∅ : Finset α)

theorem independent_avoid (_hp : 0 ≤ p) (hp' : p ≤ 1) (D : Finset α) :
    independent p (fun ω => ∀ v ∈ D, ω v = false) ≤ exp (-(p * D.card)) := by
  rw [independent_avoid_eq, mul_comm, ← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hp') (one_sub_le_exp_neg _) _

theorem independent_union (hp : 0 ≤ p) (hp' : p ≤ 1) {ι : Type} [Fintype ι]
    {E : (α → Bool) → Prop} (F : ι → (α → Bool) → Prop)
    (cover : ∀ ω, E ω → ∃ i, F i ω) {b : ℝ} (bound : ∀ i, independent p (F i) ≤ b) :
    independent p E ≤ Fintype.card ι * b := by
  calc
    _ ≤ ∑ i, independent p (F i) := by
      unfold independent
      rw [sum_comm]
      refine sum_le_sum fun ω _ => ?_
      let w := ∏ v, (if ω v then p else 1 - p)
      have hw : 0 ≤ w := by
        refine prod_nonneg fun v _ => ?_
        split
        · exact hp
        · exact sub_nonneg.mpr hp'
      have nn (i : ι) (_ : i ∈ univ) : 0 ≤ (if F i ω then w else 0) := by
        split
        · exact hw
        · exact le_rfl
      by_cases he : E ω
      · obtain ⟨i, hi⟩ := cover ω he
        rw [if_pos he]
        simpa only [if_pos hi] using single_le_sum nn (mem_univ i)
      · rw [if_neg he]
        exact sum_nonneg nn
    _ ≤ ∑ _ : ι, b := sum_le_sum fun i _ => bound i
    _ = _ := by simp

end CubeCrossing.RandomHull
