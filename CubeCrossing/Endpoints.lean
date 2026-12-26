import CubeCrossing.Budgets
import CubeCrossing.Angles

/-! # Explicit scalar bounds at the endpoints of the crossing interval -/

namespace CubeCrossing

open Real

private theorem triple_pow {n : ℕ} {x y : ℝ} (hn : 512 ≤ n) (hx : 0 < x)
    (hxy : (1 + 1/100) * x ≤ y) : 3 * x ^ n < y ^ n := by
  have hn' : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (3 : ℝ) < (1 + 1/100) ^ n := by
    refine lt_of_lt_of_le ?_ (one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1/100) n)
    linarith
  refine (mul_lt_mul_of_pos_right h (pow_pos hx n)).trans_le ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hxy n

theorem scale_large {n : ℕ} (hn : 512 ≤ n) : 3 < scale n := by
  simpa [scale] using triple_pow hn (by norm_num : (0 : ℝ) < 1)
    (show (1 + 1/100) * 1 ≤ √3 from le_sqrt_of_sq_le (by norm_num))

theorem firstRank_large {n : ℕ} (hn : 512 ≤ n) : n + 1 < firstRank n := by
  calc
    n + 1 < n ^ 2 := by nlinarith
    _ ≤ n ^ 3 := pow_le_pow_right₀ (by omega) (by decide)
    _ ≤ firstRank n := Nat.le_mul_of_pos_right _ (by positivity)

/-- The third grid point lies beyond the interval controlled by the small tail. -/
theorem third_large {n : ℕ} (hn : 512 ≤ n) :
    3 / scale n < exp (-Eulerian.node n 3) := by
  have h := (Eulerian.end_node (n := n) (j := 3) (by omega) (by decide) (by omega)).2
  have hn' : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : Eulerian.node n 3 ≤ n * (2/5 : ℝ) := by
    norm_num at h
    linarith
  have he : exp (2/5) ≤ 5/3 := by
    refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  rw [exp_neg, ← one_div, div_lt_div_iff₀ (by unfold scale; positivity) (exp_pos _), one_mul]
  have ht := exp_le_exp.mpr hx
  rw [exp_nat_mul] at ht
  refine (mul_le_mul_of_nonneg_left (ht.trans (pow_le_pow_left₀ (exp_pos _).le he n))
    (by norm_num : (0 : ℝ) ≤ 3)).trans_lt ?_
  exact triple_pow hn (by norm_num) (le_sqrt_of_sq_le (by norm_num))

theorem finish_large {n : ℕ} (hn : 512 ≤ n) :
    5/2 ≤ (((2 ^ n : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) / scale n := by
  have h₁ := (budgets_of_ge hn).halves
  have h₂ : 3 * scale n < 2 ^ n :=
    triple_pow hn (by positivity) (by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  rw [le_div_iff₀ (by unfold scale; positivity), Nat.cast_pow, Nat.cast_ofNat]
  linarith only [h₁, h₂, scale_large hn, Nat.cast_nonneg (α := ℝ) (budget n 1 (cutoff n))]

/-- Rounding down the cutoff costs at most a factor of two. -/
private theorem cutoff_bound (n : ℕ) :
    (2 : ℝ) ^ (n - cutoff n) ≤ 2 * (43/25) ^ n := by
  apply le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) (by positivity)
  rw [← pow_mul, mul_pow, ← pow_mul, mul_comm n 50, pow_mul (43/25 : ℝ)]
  have h : (n - cutoff n) * 50 ≤ 50 + 39 * n := by unfold cutoff; omega
  refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h).trans ?_
  rw [pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) n)
    (by positivity)

/-- The exponential slack absorbs the cubic factor in the first rank. -/
private theorem cubic_bound {n : ℕ} (hn : 4096 ≤ n) :
    4 * (n : ℝ) ^ 3 ≤ (151/150 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 4096 = 64 * 64 by decide, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (38/25 : ℝ) ≤ (151/150) ^ 64) 64)
    norm_num
  | succ n hn ih =>
    have hn' : (4096 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_add_one, pow_succ (151/150 : ℝ)]
    calc
      _ ≤ 4 * ((n : ℝ) * (501/500)) ^ 3 := by gcongr; linarith
      _ = 4 * (n : ℝ) ^ 3 * (501/500) ^ 3 := by ring
      _ ≤ _ := mul_le_mul ih (by norm_num) (by positivity) (by positivity)

theorem start_large {n : ℕ} (hn : 4096 ≤ n) :
    ((firstRank n : ℝ) - ((n + 1 : ℕ) : ℝ)) / scale n ≤ 1/2 := by
  have h := mul_le_mul (cubic_bound hn) (cutoff_bound n) (by positivity) (by positivity)
  rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc (2 : ℝ), ← mul_pow] at h
  have hb : (151/150 : ℝ) * (43/25) ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  have h' := pow_le_pow_left₀ (by positivity) hb n
  rw [div_le_iff₀ (by unfold scale; positivity), firstRank, scale]
  push_cast
  linarith only [h, h', Nat.cast_nonneg (α := ℝ) n]

open Filter Topology in
/-- The starting rank for simultaneous coverage is negligible on the transition scale. -/
theorem firstRank_small :
    Tendsto (fun n : ℕ => (firstRank n : ℝ) / scale n) atTop (𝓝 0) := by
  have hq : (151/150 : ℝ) * (43/25) / √3 < 1 := by
    rw [div_lt_one (by positivity)]
    exact lt_sqrt_of_sq_lt (by norm_num)
  refine tendsto_const_nhds.squeeze' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity) hq) ?_ ?_
  · exact Eventually.of_forall fun n => by unfold scale; positivity
  filter_upwards [eventually_ge_atTop 4096] with n hn
  rw [div_pow, firstRank, scale]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := mul_le_mul (cubic_bound hn) (cutoff_bound n) (by positivity) (by positivity)
  rw [mul_pow]
  linarith only [h, show 0 ≤ (n : ℝ)^3 * 2^(n - cutoff n) by positivity]

end CubeCrossing
