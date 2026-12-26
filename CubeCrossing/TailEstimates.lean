import CubeCrossing.Theorem
import CubeCrossing.SeriesBound

/-! # Controlling the cubic and fourth-order remainders

Evaluate the positive Eulerian row once at w=(4/5)^n. In the cube series
the largest individual terms are then exactly those at indices 3 and 4.
A comparison with the series at n=1 bounds the full sum, and rescaling
from w to u/S bounds both tails of the perturbed numerator.
-/

namespace CubeCrossing
noncomputable section
open Polynomial Finset Real

private theorem largest_term (m : ℕ) :
    ((m:ℝ)+1) * (4/5:ℝ)^m ≤ 5 * (4/5:ℝ)^4 := by
  by_cases hm : 4 ≤ m
  · induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      apply le_trans _ ih
      have h : (4:ℝ) ≤ m := by exact_mod_cast hm
      rw [Nat.cast_succ, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h : m ≤ 3 := by omega
    interval_cases m <;> norm_num

private theorem eulerian_at_tilt {n : ℕ} (hn : 1 ≤ n) :
    (Eulerian.A n).eval ((4/5:ℝ)^n) ≤ 25 * (5:ℝ)^n * ((4/5:ℝ)^n)^4 := by
  have hw : (4/5:ℝ)^n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have ha := cube_series hn (by positivity) hw
  have hb := cube_series (n := 1) le_rfl (z := 4/5) (by norm_num) (by norm_num)
  norm_num at hb
  let M := 5 * (4/5:ℝ)^4
  have hm : 1 ≤ M := by unfold M; norm_num
  have bound (i : ℕ) :
      ((i:ℝ)+1)^n * ((4/5:ℝ)^n)^i ≤ M^n * (((i:ℝ)+1)*(4/5:ℝ)^i) := by
    rw [← pow_mul, mul_comm n i, pow_mul, ← mul_pow]
    have eq : ∀ y : ℝ, y ^ n = y ^ (n-1) * y := fun y => by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [eq (((i:ℝ)+1)*(4/5:ℝ)^i)]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (largest_term i) _).trans
        (pow_le_pow_right₀ hm (Nat.sub_le _ _))) (by positivity)
  have h := hasSum_le bound ha (hb.mul_left (M^n))
  have h1 : 0 < 1-(4/5:ℝ)^n := sub_pos.mpr hw
  have h2 : (1-(4/5:ℝ)^n)^(n+1) ≤ 1 :=
    pow_le_one₀ h1.le (sub_le_self _ (by positivity))
  have hr : 0 < (Eulerian.A n).eval ((4/5:ℝ)^n) := Eulerian.eval_pos hn (by positivity)
  refine (le_div_iff₀ (pow_pos h1 (n+1)) |>.mpr (show _ ≤ _ from ?_)).trans (h.trans ?_)
  · exact mul_le_of_le_one_right hr.le h2
  · unfold M
    rw [mul_pow, ← pow_mul, mul_comm 4 n, pow_mul]
    exact le_of_eq (by ring)

private theorem scale_vs_tilt {n : ℕ} (hn : 1000000 ≤ n) :
    3 ≤ scale n * (4/5:ℝ)^n := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 3/2 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  rw [scale, ← mul_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (by linarith : (1:ℝ)+1/5 ≤ √3 * (4/5)) n)
  refine le_trans ?_ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/5) n)
  linarith

private theorem scale_cubic {n : ℕ} (hn : 1000000 ≤ n) :
    225 * n * (5:ℝ)^n ≤ scale n ^ 3 := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hh : exp (1/40) ≤ 33/32 :=
    (exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  have hbase : exp (1/40)*5 ≤ (√3)^3 := by
    rw [pow_succ, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [hh, show 173/100 ≤ √3 from le_sqrt_of_sq_le (by norm_num)]
  have hpow : 225 * (n:ℝ) ≤ exp (1/40)^n := by
    rw [← exp_nat_mul]
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (by positivity))
    nlinarith
  rw [scale, ← pow_mul, mul_comm n 3, pow_mul]
  refine (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (5:ℝ)^n)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase _

private theorem tail_at_tilt {n k : ℕ} {P : ℤ[X]} {u : ℝ} (hn : 1000000 ≤ n)
    (hk : 3 ≤ k) (hd : P.natDegree = n-1)
    (h : ∀ i : ℕ, 3 ≤ i → i < n → |(realPoly P).coeff i| ≤ (Eulerian.A n).coeff i)
    (hu : 0 < u) (hu' : u ≤ 3) (hk' : k ≤ n) :
    |((realPoly P).eval (-u / scale n) -
      ∑ i ∈ range k, (realPoly P).coeff i * (-u / scale n)^i) / u| ≤
      (u / (scale n * (4/5:ℝ)^n))^k * (25 * (5:ℝ)^n * ((4/5:ℝ)^n)^4) / u := by
  have hn' : 1 ≤ n := by omega
  have hdeg : (realPoly P).natDegree < n := by rw [realPoly_degree, hd]; omega
  have adeg : (Eulerian.A n).natDegree < n := by rw [Eulerian.A_natDegree hn']; omega
  let w := (4/5:ℝ)^n
  let r := u / (scale n * w)
  have hs : 0 < scale n := by unfold scale; positivity
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity)).mpr (hu'.trans (scale_vs_tilt hn))
  have hbound (i : ℕ) (hi : i ∈ range n \ range k) :
      |(realPoly P).coeff i * (-u / scale n)^i| ≤ r^k * ((Eulerian.A n).coeff i * w^i) := by
    have hi' := mem_sdiff.mp hi
    have hil : k ≤ i := Nat.le_of_not_lt (fun h' => hi'.2 (mem_range.mpr h'))
    have hir := mem_range.mp hi'.1
    have he : |-u / scale n| = r*w := by
      rw [abs_div, abs_neg, abs_of_pos hs, abs_of_pos hu]
      unfold r
      field_simp
    rw [abs_mul, abs_pow, he, mul_pow, ← mul_assoc, mul_comm |(realPoly P).coeff i|,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_of_le_one hr.le hr' hil)
      (h i (hk.trans hil) hir) (abs_nonneg _) (by positivity)) (by positivity)
  rw [abs_div, abs_of_pos hu, eval_eq_sum_range' hdeg, ← sum_sdiff_eq_sub (range_mono hk')]
  apply div_le_div_of_nonneg_right _ hu.le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (eulerian_at_tilt hn')) (pow_nonneg hr.le _)
  rw [eval_eq_sum_range' adeg]
  exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ =>
    (mul_pos (Eulerian.A_coeff_pos hn' i (mem_range.mp hi)) (pow_pos hw _)).le)

private theorem tail_three {n : ℕ} {u : ℝ} (hn : 1000000 ≤ n)
    (hu : 0 < u) (hu' : u ≤ 3) :
    (u / (scale n * (4/5:ℝ)^n))^3 * (25 * (5:ℝ)^n * ((4/5:ℝ)^n)^4) / u ≤ 1/(n:ℝ) := by
  have hs : 0 < scale n := by unfold scale; positivity
  have hw : (4/5:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let w := (4/5:ℝ)^n
  have hw' : 0 < w := by unfold w; positivity
  calc
    _ = 25 * u^2 * (5:ℝ)^n * w / scale n ^ 3 := by
      change (u / (scale n * w))^3 * (25 * (5:ℝ)^n * w^4) / u = _
      field_simp
    _ ≤ 25 * 3^2 * (5:ℝ)^n * 1 / scale n ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hu' 2) (by norm_num)) (by positivity))
        hw hw'.le (by positivity)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [scale_cubic hn]

private theorem tail_four {n : ℕ} {u : ℝ} (hn : 1000000 ≤ n)
    (hu : 0 < u) (hu' : u ≤ 3) :
    (u / (scale n * (4/5:ℝ)^n))^4 * (25 * (5:ℝ)^n * ((4/5:ℝ)^n)^4) / u ≤
      (1/scale n)/8 := by
  have hs : 0 < scale n := by unfold scale; positivity
  have hn' : (24:ℝ) ≤ n := by exact_mod_cast (show 24 ≤ n by omega)
  let w := (4/5:ℝ)^n
  have hw : 0 < w := by unfold w; positivity
  calc
    _ = 25 * u^3 * (5:ℝ)^n / scale n ^ 4 := by
      change (u / (scale n * w))^4 * (25 * (5:ℝ)^n * w^4) / u = _
      field_simp
    _ ≤ 25 * 3^3 * (5:ℝ)^n / scale n ^ 4 := by
      gcongr
    _ ≤ _ := by
      field_simp
      linarith only [scale_cubic hn, mul_le_mul_of_nonneg_right hn' (show 0 ≤ (5:ℝ)^n by positivity)]

/-- The coefficient bounds from index three on imply both remainder estimates.
The normalized tail is at most 1/n and its part above degree three is at most
1/(8S), uniformly in the sample size. -/
theorem tails_of_coeff {n : ℕ} {P : ℤ[X]} (hn : 1000000 ≤ n) (hc : P.coeff 0 = 1)
    (hd : P.natDegree = n-1)
    (h : ∀ i : ℕ, 3 ≤ i → i < n → |(realPoly P).coeff i| ≤ (Eulerian.A n).coeff i) :
    (∀ u : ℝ, 0 < u → u ≤ 3 → |tail P (scale n) u| ≤ 1/(n:ℝ)) ∧
    TailBound P (scale n) := by
  have first (u : ℝ) : (∑ i ∈ range 3, (realPoly P).coeff i * (-u / scale n)^i) =
      1 - a P (scale n) * u + b P (scale n) * u^2 := by
    simp [sum_range_succ, realPoly, coeff_map, hc, a, b]
    ring
  constructor
  · intro u hu hu'
    have ht := tail_at_tilt (k := 3) hn le_rfl hd h hu hu' (by omega)
    rw [first] at ht
    exact ht.trans (tail_three hn hu hu')
  · intro u hu hu'
    have ht := tail_at_tilt (k := 4) hn (by decide) hd h hu hu' (by omega)
    rw [sum_range_succ, first] at ht
    suffices he : fourthTail P (scale n) u =
        ((realPoly P).eval (-u / scale n) -
        (1 - a P (scale n) * u + b P (scale n) * u^2 +
         (realPoly P).coeff 3 * (-u/scale n)^3)) / u by
      rw [he]
      exact ht.trans (tail_four hn hu hu')
    have hs : 0 < scale n := by unfold scale; positivity
    have h₃ : (realPoly P).coeff 3 = (P.coeff 3 : ℝ) := by rw [realPoly, coeff_map]; rfl
    rw [fourthTail, tail, h₃]
    field_simp
    ring

end
end CubeCrossing
