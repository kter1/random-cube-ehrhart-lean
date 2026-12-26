import CubeCrossing.Theorem
import Mathlib.Data.Nat.Choose.Bounds

/-! # Explicit bounds for both insertion budgets

A single binomial tilt at 1/3 handles the two different truncations.
No appeal to an asymptotic entropy estimate is needed.
-/

namespace CubeCrossing

theorem budget_tilt (n r k : ℕ) (hk : k ≤ n+1) :
    (budget n r k : ℝ) ≤ ((r : ℝ)/3 + 1)^n * 3^k := by
  rw [budget, Nat.cast_sum, add_pow, Finset.sum_mul]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hk) (by intros; positivity))
  apply Finset.sum_le_sum
  intro j hj
  rw [Nat.cast_mul, Nat.cast_pow]
  calc
    _ = ((r : ℝ) / 3)^j * 1^(n-j) * (n.choose j : ℝ) * 3^j := by
      rw [div_pow, one_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le) (by positivity)

private theorem tilt_factor {n k p q : ℕ} {x : ℝ} (hq : 0 < q) (hx : 0 ≤ x)
    (hk : k*q ≤ p*n) (hb : (3:ℝ)^p ≤ x^q) : (3:ℝ)^k ≤ x^n := by
  apply le_of_pow_le_pow_left₀ hq.ne' (by positivity)
  rw [← pow_mul, ← pow_mul, mul_comm n q, pow_mul x]
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk
  rw [pow_mul (3:ℝ) p] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) hb n)

theorem halves_exp (n : ℕ) : (budget n 1 (cutoff n) : ℝ) ≤ (128/75 : ℝ)^n := by
  have hf : (3:ℝ)^(cutoff n) ≤ (32/25 : ℝ)^n :=
    tilt_factor (q := 9) (p := 2) (by decide) (by norm_num)
      (by unfold cutoff; omega) (by norm_num)
  refine (budget_tilt n 1 _ (by unfold cutoff; omega)).trans ?_
  refine (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ ((1:ℕ)/3 + (1:ℝ))^n)).trans ?_
  rw [← mul_pow]
  norm_num

theorem thirds_exp {n : ℕ} (hn : 150 ≤ n) :
    (budget n 2 ((3*cutoff n+1)/2) : ℝ) ≤ (5/2 : ℝ)^n := by
  have hf : (3:ℝ)^((3*cutoff n+1)/2) ≤ (3/2 : ℝ)^n :=
    tilt_factor (q := 3) (p := 1) (by decide) (by norm_num)
      (by unfold cutoff; omega) (by norm_num)
  refine (budget_tilt n 2 _ (by unfold cutoff; omega)).trans ?_
  refine (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ ((2:ℕ)/3 + (1:ℝ))^n)).trans ?_
  rw [← mul_pow]
  norm_num

private theorem decay {n : ℕ} (hn : 512 ≤ n) : (99/100:ℝ)^n ≤ 1/108 := by
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num) hn).trans ?_
  rw [show 512 = 64*8 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (by norm_num : (99/100:ℝ)^64 ≤ 11/20) 8).trans
    (by norm_num)

private theorem damp {n : ℕ} {x y : ℝ} (hn : 512 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 99/100*y) : x^n ≤ y^n/108 := by
  refine (pow_le_pow_left₀ hx hxy n).trans ?_
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_right (decay hn) (pow_nonneg hy n) using 1
  ring

private theorem size {n : ℕ} (hn : 4 ≤ n) : ((n+1 : ℕ) : ℝ) ≤ (3/2:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]
    push_cast at ih ⊢
    linarith

theorem budgets_of_ge {n : ℕ} (hn : 512 ≤ n) : Budgets n (cutoff n) (scale n) := by
  have hs : 173/100 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : (budget n 1 (cutoff n) : ℝ) ≤ scale n / 108 :=
    (halves_exp n).trans (damp hn (by norm_num) (by positivity) (by linarith))
  have h2 : ((n+1 : ℕ) : ℝ) ≤ scale n / 108 :=
    (size (by omega : 4 ≤ n)).trans (damp hn (by norm_num) (by positivity) (by linarith))
  have h3 : (budget n 2 ((3*cutoff n+1)/2) : ℝ) ≤ scale n ^ 2 / 108 := by
    rw [scale, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    exact (thirds_exp (by omega : 150 ≤ n)).trans
      (damp hn (by norm_num) (by norm_num) (by norm_num))
  have h4 : ((n+1).choose 2 : ℝ) ≤ ((n+1:ℕ) : ℝ)^2 := by
    exact_mod_cast Nat.choose_le_pow (n+1) 2
  have h5 := pow_le_pow_left₀ (by positivity) h2 2
  have h6 := mul_le_mul h2 h1 (by positivity) ((by positivity : (0:ℝ) ≤ ↑(n+1 : ℕ)).trans h2)
  constructor
  · linarith only [h1, h2, show 0 < scale n by unfold scale; positivity]
  · linarith only [h3, h4, h5, h6, sq_nonneg (scale n)]

end CubeCrossing
