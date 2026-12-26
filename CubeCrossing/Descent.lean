import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The Eulerian descent polynomial

The Eulerian recurrence gives positive coefficients in exactly degrees zero through n-1.
We differentiate the generating series on a smaller interval inside the unit
disk, then derive reciprocity directly from the recurrence.
-/

namespace CubeCrossing.Eulerian
noncomputable section

open Polynomial Set Filter Topology

/-- Ordinary Eulerian polynomials, indexed by permutation size. -/
def A : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (1 + C (n : ℝ) * X) * A n + X * (1 - X) * derivative (A n)

@[simp] theorem A_one : A 1 = 1 := by simp [A]

theorem eval_succ (n : ℕ) (z : ℝ) :
    (A (n+1)).eval z = (1 + n*z) * (A n).eval z + z * (1-z) * (derivative (A n)).eval z := by
  rw [A]
  simp

private def series (n : ℕ) (z : ℝ) : ℝ := ∑' m : ℕ, (m : ℝ)^n * z^m

/-- Apply the operator z d/dz to the power series. -/
private theorem series_deriv (n : ℕ) {z : ℝ} (hz : |z| < 1) :
    ∃ d : ℝ, HasDerivAt (series n) d z ∧ z*d = series (n+1) z := by
  obtain ⟨r, hr, hr1⟩ := exists_between hz
  have hr0 := (abs_nonneg z).trans_lt hr
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr0]
  have hz' : z ∈ Ioo (-r) r := abs_lt.mp hr
  have hu := (summable_pow_mul_geometric_of_norm_lt_one (n+1) hr').mul_right r⁻¹
  refine ⟨∑' m : ℕ, (m : ℝ)^(n+1) * z^(m-1), ?_, ?_⟩
  · refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (m : ℕ) (y : ℝ) ↦ (m : ℝ)^n * y^m)
      (g' := fun m y ↦ (m : ℝ)^(n+1) * y^(m-1))
      hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ hz'
      (summable_pow_mul_geometric_of_norm_lt_one n hz) hz'
    · intro m y _
      simpa only [pow_succ, mul_assoc] using (hasDerivAt_pow m y).const_mul ((m : ℝ)^n)
    · intro m y hy
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg m)]
      cases m with
      | zero => simp
      | succ m =>
        rw [Nat.succ_sub_one, pow_succ r, ← mul_assoc, mul_inv_cancel_right₀ hr0.ne']
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _) (by positivity)
  · rw [series, ← tsum_mul_left]
    apply tsum_congr
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, pow_succ z]
      ring

/-- The generating series for both signs of the argument in (-1,1). -/
theorem series_eval {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : |z| < 1) :
    z * (A n).eval z = (1-z)^(n+1) * ∑' m : ℕ, (m : ℝ)^n * z^m := by
  change z * (A n).eval z = (1-z)^(n+1) * series n z
  induction n, hn using Nat.le_induction generalizing z with
  | base =>
    have hz1 := sub_ne_zero.mpr (abs_lt.mp hz).2.ne'
    simp only [A_one, eval_one, series, pow_one,
      tsum_coe_mul_geometric_of_norm_lt_one (r := z) hz]
    field_simp
  | succ n hn ih =>
    obtain ⟨d, hd, hshift⟩ := series_deriv n hz
    have hl := (hasDerivAt_id' z).fun_mul ((A n).hasDerivAt z)
    have hr := (((hasDerivAt_id' z).const_sub 1).fun_pow (n+1)).fun_mul hd
    have heq := hl.unique (hr.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with y hy
      exact ih (abs_lt.mpr hy)))
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at heq
    rw [eval_succ]
    linear_combination z*(1-z) * heq + ((n : ℝ)+1)*z * ih hz + (1-z)^(n+2) * hshift

private theorem reciprocal_succ (k : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (A (k+1)).eval z = z^k * (A (k+1)).eval z⁻¹ := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hp : HasDerivAt (fun y : ℝ ↦ y^k) ((k : ℝ)*z^k/z) z := by
      convert! hasDerivAt_pow k z using 1
      cases k with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ]; field_simp
    have hq := ((A (k+1)).hasDerivAt z⁻¹).comp z (hasDerivAt_inv hz)
    have heq := ((A (k+1)).hasDerivAt z).unique ((hp.fun_mul hq).congr_of_eventuallyEq (by
      filter_upwards [eventually_ne_nhds hz] with y hy
      exact ih hy))
    simp only [Function.comp_apply] at heq
    rw [eval_succ, eval_succ (k+1) z⁻¹, ih hz, heq, pow_succ]
    push_cast
    field_simp
    ring

/-- Symmetry of the descent polynomial, also at negative arguments. -/
theorem reciprocal {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z ≠ 0) :
    (A n).eval z = z^(n-1) * (A n).eval (1/z) := by
  cases n with
  | zero => omega
  | succ k => simpa only [one_div, Nat.succ_sub_one] using reciprocal_succ k hz

@[simp] theorem A_coeff_zero (n : ℕ) : (A n).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  induction n with
  | zero => simp [A]
  | succ n ih => simp [eval_succ, ih]

/-- The Eulerian number recurrence in degree i+1. -/
theorem A_coeff_succ (n i : ℕ) : (A (n+1)).coeff (i+1) =
    ((i : ℝ)+2) * (A n).coeff (i+1) + ((n : ℝ)-i) * (A n).coeff i := by
  have hd : (X * derivative (A n)).coeff i = (i : ℝ) * (A n).coeff i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  rw [A, add_mul, one_mul, mul_assoc (C _), mul_assoc X, sub_mul, one_mul, mul_sub,
    coeff_add, coeff_add, coeff_C_mul, coeff_X_mul, coeff_sub, coeff_X_mul, coeff_derivative,
    coeff_X_mul, hd]
  ring

theorem A_coeff_vanish {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (hi : n ≤ i) : (A n).coeff i = 0 := by
  induction n, hn using Nat.le_induction generalizing i with
  | base => simp [coeff_one, show i ≠ 0 by omega]
  | succ n hn ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [A_coeff_succ, ih (i+1) (by omega), mul_zero, zero_add]
      rcases (show n ≤ i by omega).eq_or_lt with rfl | h
      · simp
      · rw [ih i h.le, mul_zero]

theorem A_coeff_pos {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (hi : i < n) : 0 < (A n).coeff i := by
  induction n, hn using Nat.le_induction generalizing i with
  | base => rw [show i = 0 by omega, A_coeff_zero]; exact zero_lt_one
  | succ n hn ih =>
    cases i with
    | zero => rw [A_coeff_zero]; exact zero_lt_one
    | succ i =>
      rw [A_coeff_succ]
      have h : i < n := by omega
      have h' : (i : ℝ) < n := by exact_mod_cast h
      refine add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) ?_)
        (mul_pos (sub_pos.mpr h') (ih i h))
      rcases lt_or_ge (i+1) n with lt | ge
      · exact (ih (i+1) lt).le
      · exact (A_coeff_vanish hn _ ge).ge

theorem A_natDegree {n : ℕ} (hn : 1 ≤ n) : (A n).natDegree = n-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (A_coeff_pos hn (n-1) (by omega)).ne'
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ A_coeff_vanish hn i (by omega)

theorem eval_pos {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) : 0 < (A n).eval z := by
  have hdeg : (A n).natDegree < n := by rw [A_natDegree hn]; omega
  rw [eval_eq_sum_range' hdeg]
  exact Finset.sum_pos (fun i hi ↦ mul_pos (A_coeff_pos hn i (Finset.mem_range.mp hi))
    (pow_pos hz _)) (Finset.nonempty_range_iff.mpr (by omega))

end
end CubeCrossing.Eulerian
