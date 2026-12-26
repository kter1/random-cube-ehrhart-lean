import CubeCrossing.Descent
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! # The cube series and the small-dilation terms in (6) -/

namespace CubeCrossing
open Real

/-- The generating function for the lattice counts of the unit cube. -/
theorem cube_series {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun m : ℕ => ((m:ℝ)+1)^n * z^m) ((Eulerian.A n).eval z / (1-z)^(n+1)) := by
  have habs : |z| < 1 := by rwa [abs_of_pos hz]
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (r := z) n habs).hasSum
  have h := ((hasSum_nat_add_iff' 1).mpr hs).div_const z
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : n ≠ 0),
    zero_mul, sub_zero, Nat.cast_add_one, pow_succ z, ← mul_assoc,
    mul_div_cancel_right₀ _ hz.ne'] at h
  have heq : (∑' m : ℕ, (m:ℝ)^n * z^m) / z = (Eulerian.A n).eval z / (1-z)^(n+1) := by
    rw [div_eq_div_iff hz.ne' (pow_ne_zero _ (sub_pos.mpr hz').ne'), mul_comm,
      ← Eulerian.series_eval hn habs, mul_comm]
  rwa [heq] at h

/-- The central interval includes the manuscript’s entire range from 1/n. -/
theorem central_range {n : ℕ} (hn : 1000000 ≤ n) :
    (n:ℝ) ≤ exp (n/4000) := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (16000:ℝ)^4 ≤ n^3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn' 3)
  calc
    _ ≤ ((n:ℝ)/16000)^4 := by
      rw [div_pow, le_div_iff₀ (by norm_num)]
      calc
        _ ≤ (n:ℝ) * n^3 := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = _ := by ring
    _ ≤ exp (n/16000)^4 :=
      pow_le_pow_left₀ (by positivity) (le_trans (le_add_of_nonneg_right zero_le_one)
        (add_one_le_exp _)) _
    _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring

private theorem polynomial_cost (n : ℕ) : exp ((n:ℝ)/4000)^2000 ≤ 2^n := by
  have h₃ : exp (1/2) ≤ 2 :=
    (exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  calc
    _ = exp (1/2)^n := by rw [← exp_nat_mul, ← exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h₃ _

private theorem denominator {n : ℕ} (hn : 1000000 ≤ n)
    {z : ℝ} (hz : 1/Real.exp ((n:ℝ)/4000) ≤ z) (hz' : z < 1) :
    (1000:ℝ)^n ≤ (Eulerian.A n).eval z / (1-z)^(n+1) := by
  have hz₀ : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hs := cube_series (by omega : 1 ≤ n) hz₀ hz'
  calc
    _ = ((1000:ℝ)*2)^n / 2^n := by
      rw [mul_pow, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ (((2000:ℕ):ℝ)+1)^n / exp ((n:ℝ)/4000)^2000 :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by norm_num) _)
        (by positivity) (polynomial_cost n)
    _ = (((2000:ℕ):ℝ)+1)^n * (1/Real.exp ((n:ℝ)/4000))^2000 := by
      rw [div_pow, one_pow, mul_one_div]
    _ ≤ (((2000:ℕ):ℝ)+1)^n * z^2000 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz _) (by positivity)
    _ ≤ _ := le_hasSum hs 2000 (fun _ _ => by positivity)

/-- The first 500 terms can be bounded trivially and still preserve (6).
The denominator uses one fixed index throughout the interval exp(-n/4000) ≤ z < 1. -/
theorem small_terms {n : ℕ} (hn : 1000000 ≤ n)
    {z : ℝ} (hz : 1/Real.exp ((n:ℝ)/4000) ≤ z) (hz' : z < 1) :
    500 * (500:ℝ)^n + (61/100:ℝ)^n * ((Eulerian.A n).eval z / (1-z)^(n+1)) ≤
      (62/100:ℝ)^n * ((Eulerian.A n).eval z / (1-z)^(n+1)) := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (1000:ℝ) ≤ (1+1/100)^n := by
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/100) n)
    linarith only [hn']
  have h₂ : (1000:ℝ) * 500^n ≤ (62/100:ℝ)^n * 1000^n := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₃ : 2 * (61/100:ℝ)^n ≤ (62/100:ℝ)^n := by
    refine (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (2:ℝ) ≤ 1000) h₁)
      (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hd := denominator hn hz hz'
  have hd₀ := le_trans (by positivity) hd
  linarith only [h₂.trans (mul_le_mul_of_nonneg_left hd (by positivity)),
    mul_le_mul_of_nonneg_right h₃ hd₀]

end CubeCrossing
