import CubeCrossing.Descent

/-! # Relative errors in Eulerian coefficients

At a negative argument the total absolute error is bounded by the sum of
coefficient errors evaluated at the corresponding positive argument.
The second estimate lets the linear term vary independently.
-/

namespace CubeCrossing.Eulerian
open Polynomial Finset

variable {P : ℝ[X]} {n : ℕ} {δ z : ℝ}

private theorem absolute_error (hn : 1 ≤ n) (hd : P.natDegree ≤ n-1) (hz : 0 < z) :
    |P.eval (-z) - (A n).eval (-z)| ≤
      ∑ i ∈ range n, |P.coeff i - (A n).coeff i| * z^i := by
  have hp : P.natDegree < n := by omega
  have ha : (A n).natDegree < n := by rw [A_natDegree hn]; omega
  rw [eval_eq_sum_range' hp, eval_eq_sum_range' ha, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl ?_)
  intro i _
  rw [← sub_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hz]

private theorem relative_error (a : ℝ) {b : ℝ} (hb : 0 < b) :
    |a - b| = |a / b - 1| * b := by
  rw [div_sub_one hb.ne', abs_div, abs_of_pos hb, div_mul_cancel₀ _ hb.ne']

/-- Perturbing every coefficient by less than a common fraction preserves a
strict error bound after evaluation. -/
theorem eval_close (hn : 1 ≤ n) (hd : P.natDegree ≤ n-1) (hz : 0 < z)
    (h : ∀ i : ℕ, i < n → |P.coeff i / (A n).coeff i - 1| < δ) :
    |P.eval (-z) - (A n).eval (-z)| < δ * (A n).eval z := by
  refine (absolute_error hn hd hz).trans_lt ?_
  have ha : (A n).natDegree < n := by rw [A_natDegree hn]; omega
  rw [eval_eq_sum_range' ha, Finset.mul_sum]
  refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) ?_
  intro i hi
  have hi' := mem_range.mp hi
  have hc := A_coeff_pos hn i hi'
  rw [relative_error _ hc, mul_assoc]
  exact mul_lt_mul_of_pos_right (h i hi') (mul_pos hc (pow_pos hz _))

/-- The linear coefficient may instead have a separate absolute error. -/
theorem eval_close_except_linear (hn : 1 ≤ n) (hd : P.natDegree ≤ n-1) (hz : 0 < z)
    (hδ : 0 < δ) (h : ∀ i : ℕ, i < n → i ≠ 1 → |P.coeff i / (A n).coeff i - 1| ≤ δ) :
    |P.eval (-z) - (A n).eval (-z)| ≤
      δ * (A n).eval z + |P.coeff 1 - (A n).coeff 1| * z := by
  refine (absolute_error hn hd hz).trans ?_
  have ha : (A n).natDegree < n := by rw [A_natDegree hn]; omega
  rw [eval_eq_sum_range' ha, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range n, (δ * ((A n).coeff i * z^i) +
        if i = 1 then |P.coeff 1 - (A n).coeff 1| * z else 0) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hc := A_coeff_pos hn i hi'
      by_cases h1 : i = 1
      · subst i
        rw [if_pos rfl, pow_one]
        exact le_add_of_nonneg_left (mul_nonneg hδ.le (mul_nonneg hc.le hz.le))
      · rw [if_neg h1, add_zero, relative_error _ hc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (h i hi' h1) (mul_pos hc (pow_pos hz _)).le
    _ ≤ _ := by
      rw [sum_add_distrib, Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact add_le_add_right (by positivity) _

end CubeCrossing.Eulerian
