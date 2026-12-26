import CubeCrossing.Descent
import Mathlib.Tactic.Linarith

/-! # The quadratic term in the Eulerian polynomial

The recurrence gives an exact formula for the quadratic coefficient. Its
contribution alone supplies a lower bound at every positive argument.
-/

namespace CubeCrossing.Eulerian
open Polynomial Finset

theorem A_linear (n : ℕ) : (A n).coeff 1 = (2 : ℝ)^n - (n+1) := by
  induction n with
  | zero => norm_num [A, coeff_one]
  | succ n ih =>
    rw [A_coeff_succ n 0, A_coeff_zero, ih, pow_succ]
    push_cast
    ring

theorem A_quadratic (n : ℕ) : (A n).coeff 2 =
    (3 : ℝ)^n - (n+1) * 2^n + n * ((n : ℝ)+1)/2 := by
  induction n with
  | zero => norm_num [A, coeff_one]
  | succ n ih =>
    rw [A_coeff_succ n 1, A_linear, ih, pow_succ (3 : ℝ), pow_succ (2 : ℝ)]
    push_cast
    ring

private theorem correction_bound {n : ℕ} (hn : 8 ≤ n) :
    2 * ((n : ℝ)+1) * 2^n ≤ (3 : ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Nat.cast_add_one, pow_succ (2 : ℝ), pow_succ (3 : ℝ)]
    linarith only [ih, mul_le_mul_of_nonneg_right h (show 0 ≤ (2 : ℝ)^n by positivity)]

theorem A_quadratic_lower {n : ℕ} (hn : 512 ≤ n) : (3 : ℝ)^n/2 ≤ (A n).coeff 2 := by
  rw [A_quadratic]
  linarith only [correction_bound (n := n) (by omega), show 0 ≤ (n : ℝ)*(n+1) by positivity]

theorem eval_quadratic {n : ℕ} {z : ℝ} (hn : 512 ≤ n) (hz : 0 < z) :
    (3 : ℝ)^n/2*z^2 ≤ (A n).eval z := by
  have hn' : 1 ≤ n := by omega
  have hdeg : (A n).natDegree < n := by rw [A_natDegree hn']; omega
  rw [eval_eq_sum_range' hdeg]
  refine (mul_le_mul_of_nonneg_right (A_quadratic_lower hn) (sq_nonneg z)).trans ?_
  exact single_le_sum (f := fun i ↦ (A n).coeff i * z^i)
    (fun i hi ↦ (mul_pos (A_coeff_pos hn' i (mem_range.mp hi)) (pow_pos hz _)).le)
    (mem_range.mpr (by omega : 2 < n))

end CubeCrossing.Eulerian
