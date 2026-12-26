import CubeCrossing.Poles
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-! # The pole expansions in (C.3) from the Fourier expansion of the cotangent -/

namespace CubeCrossing.Eulerian
open Complex
open scoped Real

/-- Rescale the cotangent expansion at `t/2 + x/(2π) I`. -/
theorem qexp_poles {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (∑' m : ℕ, (m : ℂ) ^ n * exp (-(x : ℂ) + (t : ℂ) * π * I) ^ m) =
      (n.factorial : ℂ) * poleSum (n + 1) x t := by
  let z : UpperHalfPlane := ⟨⟨t / 2, x / (2 * π)⟩, show 0 < x / (2 * π) by positivity⟩
  have hz : 2 * π * I * (z : ℂ) = -(x : ℂ) + (t : ℂ) * π * I := by
    apply Complex.ext <;> simp [z, mul_re, mul_im] <;> field_simp
  have hk (k : ℤ) : (x : ℂ) - ((t : ℂ) + 2 * k) * π * I =
      -2 * π * I * ((z : ℂ) + k) := by
    linear_combination hz
  have hp : poleSum (n + 1) x t = ((-2 * π * I) ^ (n + 1))⁻¹ *
      ∑' k : ℤ, 1 / ((z : ℂ) + k) ^ (n + 1) := by
    rw [poleSum, ← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [pole, hk, mul_pow, one_div, one_div, mul_inv]
  rw [hp, EisensteinSeries.qExpansion_identity hn z, hz]
  have hf : (n.factorial : ℂ) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have cancel (a b : ℂ) (ha : a ≠ 0) :
      b = (n.factorial : ℂ) * (a⁻¹ * (a / n.factorial * b)) := by field_simp
  exact cancel _ _ (by simp [Real.pi_ne_zero])

/-- The positive exponential sum is the real part of the even-pole expansion. -/
theorem qexp_even {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    (∑' m : ℕ, (m : ℝ) ^ n * Real.exp (-(m : ℝ) * x)) =
      (n.factorial : ℝ) * (poleSum (n + 1) x 0).re := by
  have h : (↑(∑' m : ℕ, (m : ℝ) ^ n * Real.exp (-(m : ℝ) * x)) : ℂ) =
      (n.factorial : ℂ) * poleSum (n + 1) x 0 := by
    rw [← qexp_poles hn hx, ofReal_tsum]
    apply tsum_congr
    intro m
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
    simp [ofReal_exp]
  simpa using congrArg Complex.re h

/-- The alternating sum begins with positive sign at `m = 1`. -/
theorem qexp_odd {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    (∑' m : ℕ, (-1 : ℝ) ^ (m - 1) * ((m : ℝ) ^ n * Real.exp (-(m : ℝ) * x))) =
      -(n.factorial : ℝ) * (poleSum (n + 1) x 1).re := by
  have h : (↑(∑' m : ℕ, (-1 : ℝ) ^ (m - 1) * ((m : ℝ) ^ n * Real.exp (-(m : ℝ) * x))) : ℂ) =
      -((n.factorial : ℂ) * poleSum (n + 1) x 1) := by
    rw [← qexp_poles hn hx, ofReal_tsum, ← tsum_neg]
    apply tsum_congr
    intro m
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul, ofReal_one, one_mul, exp_add, exp_pi_mul_I,
      mul_pow]
    cases m with
    | zero => simp [zero_pow (Nat.ne_of_gt hn)]
    | succ m =>
      simp only [Nat.succ_sub_one, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one,
        ofReal_natCast, ofReal_exp, pow_succ]
      ring
  simpa [neg_mul] using congrArg Complex.re h

end CubeCrossing.Eulerian
