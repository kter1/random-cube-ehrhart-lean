import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scalar error bounds for transferring Eulerian signs -/

namespace CubeCrossing.Eulerian
open Real

/-- In the central region the perturbation fits below the uniform sign margin. -/
theorem central_clearance {n : ℕ} (hn : 512 ≤ n) :
    (62 / 100 : ℝ) ^ n < 1 / 4 * (2 / π) ^ (n + 1) := by
  have hq : (62 / 100 : ℝ) ≤ 99 / 100 * (2 / π) := by
    rw [← mul_div_assoc, le_div_iff₀ pi_pos]
    linarith only [pi_lt_d2]
  have hd : (99 / 100 : ℝ) ^ n < 1 / 8 := by
    refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num) hn).trans_lt ?_
    rw [show 512 = 64 * 8 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by norm_num : (99 / 100 : ℝ) ^ 64 ≤ 11 / 20) 8).trans_lt
      (by norm_num)
  have hp : (1 / 8 : ℝ) ≤ 1 / 4 * (2 / π) := by
    rw [← mul_div_assoc, le_div_iff₀ pi_pos]
    linarith only [pi_le_four]
  refine (pow_le_pow_left₀ (by norm_num) hq n).trans_lt ?_
  rw [mul_pow, pow_succ', ← mul_assoc]
  exact mul_lt_mul_of_pos_right (hd.trans_le hp) (by positivity)

/-- Outside the central window the exponent in the sign margin loses at most
half the decay exponent of the error. -/
theorem outer_clearance {n : ℕ} {x γ R : ℝ} (hn : 512 ≤ n) (hg : 0 < γ)
    (hg' : γ ≤ 1 / 100) (hsize : 6 ≤ γ * (n : ℝ)) (hr : 0 ≤ R)
    (hw : 2 * π ^ 2 ≤ γ * R ^ 2) (hx : R < |x|) :
    exp (-γ * (n : ℝ)) + (99 / 100 : ℝ) ^ n <
      1 / 4 * exp (-(π ^ 2) * ((n : ℝ) + 1) / (2 * x ^ 2)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hx' : 0 < x ^ 2 := by
    rw [← sq_abs]
    exact sq_pos_of_pos (hr.trans_lt hx)
  have hw' : 2 * π ^ 2 ≤ γ * x ^ 2 := by
    have h := pow_le_pow_left₀ hr hx.le 2
    rw [sq_abs] at h
    exact hw.trans (mul_le_mul_of_nonneg_left h hg.le)
  have he : -γ * (n : ℝ) / 2 ≤ -(π ^ 2) * ((n : ℝ) + 1) / (2 * x ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hn' (sq_nonneg π)]
  have hd : (99 / 100 : ℝ) ^ n ≤ exp (-γ * (n : ℝ)) := by
    rw [mul_comm (-γ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [hg', one_sub_le_exp_neg γ]) n
  have h8 : 8 < exp (γ * (n : ℝ) / 2) := by
    refine lt_of_lt_of_le ?_ (exp_le_exp.mpr (show (3 : ℝ) ≤ γ * n / 2 by linarith only [hsize]))
    exact lt_of_lt_of_le (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3))
  have hm := mul_lt_mul_of_pos_left h8 (exp_pos (-γ * (n : ℝ)))
  rw [← exp_add, show -γ * (n : ℝ) + γ * n / 2 = -γ * n / 2 by ring] at hm
  linarith only [hd, hm, exp_le_exp.mpr he]

end CubeCrossing.Eulerian
