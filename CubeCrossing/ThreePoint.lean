import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CubeCrossing

open Polynomial

private lemma weighted_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 3 * c = 2 * a + b) : a ^ 2 * b ≤ c ^ 3 := by
  rw [show c = (2 * a + b) / 3 by linarith only [hc]]
  have h : 0 ≤ (b - a) ^ 2 * (b + 8 * a) := by positivity
  linarith only [h]

/-- A nonvanishing linear factor has constant sign on the interval. -/
private lemma linear_three_point (a S : ℝ) (hS : 0 < S)
    (hne : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → -u / S + a ≠ 0) :
    |a| ^ 2 * |-3 / S + a| ≤ |-1 / S + a| ^ 3 := by
  apply weighted_cube _ _ _ (abs_nonneg _) (abs_nonneg _)
  have hx : -1 / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hS.le
  have hy : -3 / S = 3 * (-1 / S) := by ring
  rcases le_or_gt a 0 with ha | ha
  · rw [abs_of_nonpos ha, abs_of_nonpos (show -3 / S + a ≤ 0 by linarith),
      abs_of_nonpos (show -1 / S + a ≤ 0 by linarith)]
    linarith
  · have h : 3 ≤ a * S := by
      by_contra! hu
      apply hne (a * S) (mul_pos ha hS).le hu.le
      rw [neg_div, mul_div_cancel_right₀ _ hS.ne', neg_add_cancel]
    have hb : 0 ≤ -3 / S + a := by
      rw [neg_div, neg_add_eq_sub]
      exact sub_nonneg.mpr ((div_le_iff₀ hS).mpr h)
    rw [abs_of_pos ha, abs_of_nonneg hb, abs_of_nonneg (show 0 ≤ -1 / S + a by linarith)]
    linarith

/-- Absolute values allow the estimate to pass to each factor independently. -/
private lemma three_point_abs (P : ℝ[X]) (hs : P.Splits) (S : ℝ) (hS : 0 < S)
    (hne : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → P.eval (-u / S) ≠ 0) :
    |P.eval 0| ^ 2 * |P.eval (-3 / S)| ≤ |P.eval (-1 / S)| ^ 3 := by
  induction hs using Submonoid.closure_induction with
  | one => simp
  | mem Q hQ =>
    rcases hQ with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp only [eval_C]
      exact le_of_eq (pow_succ |a| 2).symm
    · simp only [eval_add, eval_X, eval_C, zero_add] at hne ⊢
      exact linear_three_point a S hS hne
  | mul f g _ _ ihf ihg =>
    simp only [eval_mul, mul_ne_zero_iff] at hne
    simp only [eval_mul, abs_mul, mul_pow]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (ihf fun u hu hv => (hne u hu hv).1)
      (ihg fun u hu hv => (hne u hu hv).2) (by positivity) (by positivity)

/-- Three-point log-concavity for a split polynomial positive on the scaled interval. -/
theorem three_point (P : ℝ[X]) (hs : P.Splits) (S : ℝ) (hS : 0 < S)
    (hpos : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → 0 < P.eval (-u / S)) :
    (P.eval 0) ^ 2 * P.eval (-3 / S) ≤ (P.eval (-1 / S)) ^ 3 := by
  have h := three_point_abs P hs S hS fun u hu hv => (hpos u hu hv).ne'
  rw [sq_abs, abs_of_pos (hpos 3 (by norm_num) le_rfl),
    abs_of_pos (hpos 1 (by norm_num) (by norm_num))] at h
  exact h

end CubeCrossing
