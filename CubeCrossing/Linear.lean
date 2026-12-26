import CubeCrossing.Angles

/-! # A bound for the linear term on the grid from the third point onward -/

namespace CubeCrossing.Eulerian

open Real

/-- The third point is the worst case for the linear term relative to the quadratic one. -/
theorem linear_error {n j : ℕ} (hn : 512 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n) :
    (2 : ℝ) ^ n * exp (-node n j) ≤
      (99/100 : ℝ) ^ n * ((3 : ℝ) ^ n / 2 * exp (-node n j) ^ 2) := by
  have hn' : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hmax : node n j ≤ node n 3 := by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · exact (node_anti (by decide) hlt hjn).le
  have hx : node n j ≤ n * (17/50 : ℝ) := by
    have h := (end_node (n := n) (j := 3) (by omega) (by decide) (by omega)).2
    norm_num at h
    linarith
  have he : exp (17/50) ≤ 29/20 := by
    refine (exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans ?_
    norm_num
  have hpow : exp (node n j) ≤ (29/20 : ℝ) ^ n := by
    refine (exp_le_exp.mpr hx).trans ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le he n
  have hb : (2 : ℝ) ≤ (1 + 1/100) ^ n := by
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1/100) n)
    linarith
  have h : 2 * ((2 : ℝ) ^ n * exp (node n j)) ≤ (99/100 : ℝ) ^ n * 3 ^ n := by
    calc
      _ ≤ (1 + 1/100) ^ n * ((2 : ℝ) ^ n * (29/20) ^ n) := by gcongr
      _ ≤ _ := by
        rw [← mul_pow (2 : ℝ), ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) n
  have hcancel : exp (node n j) * exp (-node n j) ^ 2 = exp (-node n j) := by
    rw [sq, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hs := mul_le_mul_of_nonneg_right h (sq_nonneg (exp (-node n j)))
  rw [mul_assoc (2 : ℝ), mul_assoc ((2 : ℝ) ^ n), hcancel] at hs
  linarith only [hs]

end CubeCrossing.Eulerian
