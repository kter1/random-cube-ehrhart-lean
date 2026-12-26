import CubeCrossing.Codes
import CubeCrossing.Numerator
import CubeCrossing.SeriesBound

/-! # Grouping the integer-point codes by height -/

namespace CubeCrossing.Cone
noncomputable section
open Polynomial Finset

abbrev Fibre (n : ℕ) {ι : Type} (d : ι → ℕ) (m : ℕ) :=
  {p : ι × Shifts n // d p.1 + ∑ i, p.2 i = m}

def losses (n : ℕ) {ι : Type} (d : ι → ℕ) (m : ℕ) : ℝ :=
  Nat.card (Fibre n d m)

instance fibreFinite (n : ℕ) {ι : Type} [Finite ι] (d : ι → ℕ) (m : ℕ) :
    Finite (Fibre n d m) := by
  have lt (p : Fibre n d m) (i : Axis n) : p.val.2 i < m+1 := by
    have h : p.val.2 i ≤ ∑ j, p.val.2 j :=
      single_le_sum (f := p.val.2) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have he := p.property
    omega
  let f : Fibre n d m → ι × (Axis n → Fin (m+1)) :=
    fun p => (p.val.1, fun i => ⟨p.val.2 i, lt p i⟩)
  refine Finite.of_injective f ?_
  intro p q hpq
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · have e := congrArg Prod.fst hpq
    exact e
  funext i
  exact congrArg (fun u => (u.2 i).val) hpq

def enumerator {ι : Type} [Finite ι] (d : ι → ℕ) : ℝ[X] :=
  letI := Fintype.ofFinite ι
  ∑ a, X ^ d a

theorem enumerator_def {ι : Type} [Fintype ι] (d : ι → ℕ) :
    enumerator d = ∑ a, (X : ℝ[X]) ^ d a := by
  unfold enumerator
  congr
  exact Subsingleton.elim _ _

theorem enumerator_coeff {ι : Type} [Fintype ι] (d : ι → ℕ) (i : ℕ) :
    (enumerator d).coeff i = ∑ a, if d a = i then (1:ℝ) else 0 := by
  simp only [enumerator_def, finsetSum_coeff, coeff_X_pow]
  exact sum_congr rfl (fun a _ => by
    by_cases h : d a = i
    · simp [h]
    · simp [h, Ne.symm h])

theorem enumerator_eval {ι : Type} [Fintype ι] (d : ι → ℕ) (z : ℝ) :
    (enumerator d).eval z = ∑ a, z ^ d a := by
  simp [enumerator_def, eval_finsetSum]

theorem enumerator_vanish {n : ℕ} {ι : Type} [Finite ι] {d : ι → ℕ}
    (hd : ∀ a, d a < n) {i : ℕ} (hi : n ≤ i) : (enumerator d).coeff i = 0 := by
  letI := Fintype.ofFinite ι
  rw [enumerator_coeff]
  exact sum_eq_zero (fun a _ => if_neg ((hd a).trans_le hi).ne)

end
end CubeCrossing.Cone
