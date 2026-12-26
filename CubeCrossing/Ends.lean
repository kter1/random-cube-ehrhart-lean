import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eulerian sign bound near the ends of the grid

In the interval from n/j to (n+1)/j, the terms on either side of j decrease
by at least a factor of nine at each step. Summing the step inequalities
bounds each tail by one eighth of the central term.
-/

namespace CubeCrossing.Eulerian

open Real Finset

noncomputable def weight (n : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ)^n * exp (-(m : ℝ)*x)

theorem weight_nonneg (n : ℕ) (x : ℝ) (m : ℕ) : 0 ≤ weight n x m := by
  unfold weight
  positivity

theorem summable_weight (n : ℕ) {x : ℝ} (hx : 0 < x) : Summable (weight n x) := by
  unfold weight
  simpa only [neg_mul, mul_comm x] using summable_pow_mul_exp_neg_nat_mul n hx

theorem summable_signed_weight (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable fun m ↦ (-1 : ℝ)^(m-1) * weight n x m := by
  apply (summable_weight n hx).of_norm_bounded
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (weight_nonneg n x m)]

private theorem step_right_exp {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 + u ≤ exp (u - u^2/4) := by
  have hy : 3*u/4 ≤ u - u^2/4 := by nlinarith
  have h0 : 0 ≤ 3*u/4 := by positivity
  refine le_trans ?_ (quadratic_le_exp_of_nonneg (h0.trans hy))
  linarith only [pow_le_pow_left₀ h0 hy 2, sq_nonneg u]

private theorem step_left_exp {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 - u ≤ exp (-(u + u^2/2)) := by
  have hy : u + u^2/2 < 2 := by nlinarith
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (exp_le_two_add_div_two_sub (by positivity) hy)
    (sub_nonneg.mpr hu')).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hy)]
  linarith only [show 0 ≤ u^3 by positivity]

private theorem step_weight {a b n : ℕ} {x δ : ℝ}
    (h : (a : ℝ) ≤ b * exp δ)
    (hδ : 9/4 + n * δ + (-(a : ℝ)*x) ≤ -(b : ℝ)*x) :
    9 * weight n x a ≤ weight n x b := by
  have h9 : (9 : ℝ) ≤ exp (9/4) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [sum_range_succ, Nat.factorial]
  unfold weight
  calc
    _ ≤ exp (9/4) * (((b : ℝ) * exp δ)^n * exp (-(a : ℝ)*x)) := by
      gcongr
    _ = (b : ℝ)^n * exp (9/4 + n * δ + (-(a : ℝ)*x)) := by
      rw [exp_add, exp_add, exp_nat_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hδ) (by positivity)

/-- Summing the two step estimates on opposite sides of the peak. -/
private theorem total_le {f : ℕ → ℝ} {j : ℕ} (hf : Summable f) (h0 : 0 ≤ f 0)
    (left : ∀ m < j, 9 * f m ≤ f (m+1))
    (right : ∀ m ≥ j, 9 * f (m+1) ≤ f m) :
    4 * (∑' m, f m) ≤ 5 * f j := by
  have hl : 9 * ∑ m ∈ range j, f m ≤ ∑ m ∈ range j, f (m+1) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun m hm ↦ left m (mem_range.mp hm)
  have hshift := (sum_range_succ' f j).symm.trans (sum_range_succ f j)
  have ht := (summable_nat_add_iff j).mpr hf
  have ht' := (summable_nat_add_iff 1).mpr ht
  have hr := (ht'.mul_left 9).tsum_le_tsum (fun m ↦ by
    simpa only [Nat.add_right_comm m j 1] using right (m+j) (by omega)) ht
  rw [tsum_mul_left] at hr
  have htail := ht.tsum_eq_zero_add
  rw [zero_add] at htail
  linarith only [hf.sum_add_tsum_nat_add j, h0, hl, hshift, hr, htail]

/-- The signed sum has the sign of its largest term and retains at least
three fifths of the unsigned mass. -/
theorem end_margin {n j : ℕ} {x : ℝ} (hn : 3 ≤ n) (hj : 1 ≤ j) (h : 9*j^2 ≤ n)
    (lo : (n : ℝ)/j ≤ x) (hi : x ≤ ((n : ℝ)+1)/j) :
    3/5 * (∑' m, weight n x m) ≤ (-1 : ℝ)^(j-1) * (∑' m, (-1 : ℝ)^(m-1)*weight n x m) := by
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by linarith
  have hx : 0 < x := lt_of_lt_of_le (by positivity) lo
  have hf := summable_weight n hx
  have hg := summable_signed_weight n hx
  let u := 1 / (j : ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := by unfold u; rwa [div_le_iff₀ hj0, one_mul]
  have hju : (j : ℝ) * u = 1 := by unfold u; field_simp
  have hn' : 9 ≤ (n : ℝ)*u^2 := by
    unfold u
    field_simp
    exact_mod_cast h
  have hlo : (n : ℝ)*u ≤ x := by simpa [u, div_eq_mul_inv] using lo
  have hhi : x ≤ ((n : ℝ)+1)*u := by simpa [u, div_eq_mul_inv] using hi
  have hmass : 4 * (∑' m, weight n x m) ≤ 5 * weight n x j := by
    apply total_le hf (weight_nonneg n x 0)
    · intro m hm
      apply step_weight (δ := -(u + u^2/2))
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (step_left_exp hu hu') (by positivity))
        have hle : ((m+1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hm
        have hmu := (mul_le_mul_of_nonneg_right hle hu).trans_eq hju
        push_cast at hmu ⊢
        linarith
      · push_cast
        linarith only [hn', hu', hhi]
    · intro m hm
      apply step_weight (δ := u - u^2/4)
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (step_right_exp hu hu') (by positivity))
        have hle : (j : ℝ) ≤ m := by exact_mod_cast hm
        have hmu := mul_le_mul_of_nonneg_right hle hu
        push_cast
        linarith only [hju, hmu]
      · push_cast
        linarith only [hn', hlo]
  have hsg := hg.mul_left ((-1 : ℝ)^(j-1))
  have hsum := (hf.add hsg).le_tsum j (fun m _ ↦ by
    rcases neg_one_pow_eq_or ℝ (j-1) with h₁ | h₁ <;>
      rcases neg_one_pow_eq_or ℝ (m-1) with h₂ | h₂ <;>
      simp [h₁, h₂, weight_nonneg])
  rw [hf.tsum_add hsg, tsum_mul_left] at hsum
  have hs : (-1 : ℝ)^(j-1) * (-1 : ℝ)^(j-1) = 1 := by
    rcases neg_one_pow_eq_or ℝ (j-1) with h₁ | h₁ <;> simp [h₁]
  rw [← mul_assoc, hs, one_mul] at hsum
  linarith only [hmass, hsum]

end CubeCrossing.Eulerian
