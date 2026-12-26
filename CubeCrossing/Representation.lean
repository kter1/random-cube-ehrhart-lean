import CubeCrossing.Ends
import CubeCrossing.Poles
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The two real series, and a separate interface for the pole expansion -/

namespace CubeCrossing.Eulerian
noncomputable section
open Polynomial Real

def unsigned (n : ℕ) (x : ℝ) := ∑' m, weight n x m
def signed (n : ℕ) (x : ℝ) := ∑' m, (-1 : ℝ)^(m-1) * weight n x m

/-- Identities for the ordinary descent polynomial. -/
structure Formula (P : ℝ[X]) (n : ℕ) : Prop where
  pos : ∀ z : ℝ, 0 < z → 0 < P.eval z
  recip : ∀ z : ℝ, z ≠ 0 → P.eval z = z^(n-1) * P.eval (1/z)
  plus : ∀ x : ℝ, 0 < x →
    exp (-x) * P.eval (exp (-x)) = (1 - exp (-x))^(n+1) * unsigned n x
  minus : ∀ x : ℝ, 0 < x →
    exp (-x) * P.eval (-exp (-x)) = (1 + exp (-x))^(n+1) * signed n x

structure Expansion (n : ℕ) : Prop where
  even : ∀ x : ℝ, 0 < x →
    unsigned n x = (n.factorial:ℝ) * (poleSum (n+1) x 0).re
  odd : ∀ x : ℝ, 0 < x →
    signed n x = -(n.factorial:ℝ) * (poleSum (n+1) x 1).re

theorem formula_of_series {n : ℕ} {P : ℝ[X]} (hn : 1 ≤ n)
    (pos : ∀ z : ℝ, 0 < z → 0 < P.eval z)
    (recip : ∀ z : ℝ, z ≠ 0 → P.eval z = z^(n-1) * P.eval (1/z))
    (series : ∀ z : ℝ, |z| < 1 →
      z * P.eval z = (1-z)^(n+1) * ∑' m : ℕ, (m:ℝ)^n * z^m) :
    Formula P n := by
  have pow (x : ℝ) (m : ℕ) : exp (-x)^m = exp (-(m:ℝ)*x) := by
    rw [← exp_nat_mul]; congr 1; ring
  have inside (x : ℝ) (hx : 0 < x) : |exp (-x)| < 1 := by
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    linarith
  refine ⟨pos, recip, ?_, ?_⟩
  · intro x hx
    rw [series _ (inside x hx), unsigned]
    simp only [pow, weight]
  · intro x hx
    have eq := series (-exp (-x)) (by rw [abs_neg]; exact inside x hx)
    have hsum : (∑' m : ℕ, (m:ℝ)^n * (-exp (-x))^m) = -signed n x := by
      rw [signed, ← tsum_neg]
      apply tsum_congr
      intro m
      cases m with
      | zero => simp [weight, zero_pow (by omega : n ≠ 0)]
      | succ k =>
        rw [neg_pow, pow, weight, Nat.succ_sub_one, pow_succ (-1:ℝ) k]
        ring
    rw [hsum, sub_neg_eq_add, neg_mul, mul_neg, neg_inj] at eq
    exact eq

end
end CubeCrossing.Eulerian
