import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform probability on a finite sample space -/

namespace CubeCrossing.RandomHull
noncomputable section
open Finset

variable {Ω : Type} [Fintype Ω]

/-- Fraction of outcomes on which the event holds. -/
def chance (E : Ω → Prop) : ℝ :=
  (Nat.card {ω // E ω} : ℝ) / Fintype.card Ω

theorem chance_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : chance E ≤ chance F := by
  classical
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_subtype_mono E F h

theorem chance_le_one [Nonempty Ω] (E : Ω → Prop) : chance E ≤ 1 := by
  classical
  rw [chance, Nat.card_eq_fintype_card, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), one_mul]
  exact_mod_cast Fintype.card_subtype_le E

theorem chance_compl [Nonempty Ω] (E : Ω → Prop) : chance (fun ω => ¬ E ω) = 1 - chance E := by
  classical
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [chance, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Nat.cast_sub (Fintype.card_subtype_le E), sub_div, div_self hp]

theorem chance_empty {E : Ω → Prop} (h : ∀ ω, ¬ E ω) : chance E = 0 := by
  classical
  simp [chance, Nat.card_eq_fintype_card, h]

/-- A list of possible witnesses may overlap. No independence is required. -/
theorem chance_union {ι : Type} [Fintype ι] {E : Ω → Prop} (F : ι → Ω → Prop)
    (cover : ∀ ω, E ω → ∃ i, F i ω) {b : ℝ} (bound : ∀ i, chance (F i) ≤ b) :
    chance E ≤ Fintype.card ι * b := by
  classical
  have hs : univ.filter E ⊆ univ.biUnion (fun i => univ.filter (F i)) := by
    intro ω hω
    obtain ⟨i,hi⟩ := cover ω (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨mem_univ ω,hi⟩⟩
  have hc : (univ.filter E).card ≤ ∑ i, (univ.filter (F i)).card :=
    (card_le_card hs).trans card_biUnion_le
  calc
    chance E ≤ ∑ i, chance (F i) := by
      simp only [chance, Nat.card_eq_fintype_card, Fintype.card_subtype,
        div_eq_mul_inv, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ ∑ _i : ι, b := sum_le_sum (fun i _ => bound i)
    _ = _ := by simp

end
end CubeCrossing.RandomHull
