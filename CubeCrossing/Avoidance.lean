import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! # Missing a prescribed set in a uniform random ordering

Swapping the vertex at the next position with any vertex, while
remembering the old one, gives a counting proof without replacement.
-/

namespace CubeCrossing.RandomHull
open Real

variable {α : Type} {M m : ℕ}

private abbrev Avoid (M m : ℕ) (D : Finset α) :=
  {σ : Fin M ≃ α // ∀ i : Fin M, i.val < m → σ i ∉ D}

variable [Fintype α] [DecidableEq α]

/-- A prefix avoiding D one step longer has at most the old cardinality
times the fraction of safe vertices in the entire population. -/
private theorem avoid_step (hM : Fintype.card α = M) (hm : m < M) (D : Finset α) :
    Nat.card (Avoid M (m+1) D) * M ≤ Nat.card (Avoid M m D) * (M-D.card) := by
  classical
  let j : Fin M := ⟨m,hm⟩
  have safe (σ : Avoid M (m+1) D) : σ.val j ∉ D := σ.property j (Nat.lt_succ_self m)
  let change (σ : Avoid M (m+1) D) (x : α) : Fin M ≃ α :=
    σ.val.trans (Equiv.swap (σ.val j) x)
  have valid (σ : Avoid M (m+1) D) (x : α) (i : Fin M) (hi : i.val < m) :
      change σ x i ∉ D := by
    have ne : σ.val i ≠ σ.val j := σ.val.injective.ne (Fin.ne_of_val_ne hi.ne)
    rw [show change σ x i = _ from Equiv.trans_apply _ _ i,
      Equiv.swap_apply_def, if_neg ne]
    split
    · exact safe σ
    · exact σ.property i (by omega)
  let f : Avoid M (m+1) D × α → Avoid M m D × {x : α // x ∉ D} :=
    fun ⟨σ,x⟩ => (⟨change σ x, valid σ x⟩, ⟨σ.val j,safe σ⟩)
  have inj : Function.Injective f := by
    rintro ⟨σ,x⟩ ⟨τ,y⟩ h
    have hσ : change σ x = change τ y := congrArg (fun p => p.1.val) h
    have hj : σ.val j = τ.val j := congrArg (fun p => p.2.val) h
    have hxy := DFunLike.congr_fun hσ j
    simp only [change, Equiv.trans_apply, Equiv.swap_apply_left] at hxy
    subst y
    refine Prod.ext (Subtype.ext (Equiv.ext fun i => ?_)) rfl
    have h' := DFunLike.congr_fun hσ i
    simp only [change, Equiv.trans_apply, hj] at h'
    exact (Equiv.swap (τ.val j) x).injective h'
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := α),
    Nat.card_eq_fintype_card (α := {x : α // x ∉ D}), Fintype.card_subtype_compl,
    Fintype.card_coe, hM] at h
  exact h

/-- Count the orderings whose first m entries miss a fixed forbidden set. -/
theorem avoid_bound (hM : Fintype.card α = M) (hpos : 0 < M) (hm : m ≤ M) (D : Finset α) :
    (Nat.card {σ : Fin M ≃ α // ∀ i : Fin M, i.val < m → σ i ∉ D} : ℝ) ≤
      (Fintype.card (Fin M ≃ α) : ℝ) * Real.exp (-((m:ℝ) * D.card / M)) := by
  classical
  change (Nat.card (Avoid M m D) : ℝ) ≤ _
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, exp_zero, mul_one]
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_subtype_le (fun σ : Fin M ≃ α =>
      ∀ i : Fin M, i.val < 0 → σ i ∉ D)
  | succ m ih =>
    have hD : D.card ≤ M := (Finset.card_le_univ D).trans_eq hM
    have hp : 0 < (M:ℝ) := by positivity
    have hs : (Nat.card (Avoid M (m+1) D) : ℝ) * M ≤
        (Nat.card (Avoid M m D) : ℝ) * ((M:ℝ)-D.card) := by
      rw [← Nat.cast_sub hD]
      exact_mod_cast avoid_step hM hm D
    calc
      _ ≤ (Nat.card (Avoid M m D) : ℝ) * (1 - D.card/(M:ℝ)) := by
        rw [← mul_le_mul_iff_left₀ hp, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
        exact hs
      _ ≤ (Nat.card (Avoid M m D) : ℝ) * exp (-(D.card/(M:ℝ))) :=
        mul_le_mul_of_nonneg_left (one_sub_le_exp_neg _) (by positivity)
      _ ≤ (Fintype.card (Fin M ≃ α) : ℝ) * exp (-((m:ℝ) * D.card / M)) *
          exp (-(D.card/(M:ℝ))) :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le
      _ = _ := by rw [mul_assoc, ← exp_add, Nat.cast_succ]; congr 2; ring

end CubeCrossing.RandomHull
