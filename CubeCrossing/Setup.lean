import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite data for the one-crossing argument

We use the coefficients and evaluation of integer polynomials. At positive u,
`tail` is R(u)/u in §2b. All bounds are finite and independent of a sampling model.
-/

noncomputable section
namespace CubeCrossing
open Polynomial

def realPoly (P : ℤ[X]) : ℝ[X] := P.map (Int.castRingHom ℝ)
def a (P : ℤ[X]) (S : ℝ) : ℝ := (P.coeff 1 : ℝ) / S
def b (P : ℤ[X]) (S : ℝ) : ℝ := (P.coeff 2 : ℝ) / S ^ 2

def tail (P : ℤ[X]) (S u : ℝ) : ℝ :=
  ((realPoly P).eval (-u / S) - (1 - a P S * u + b P S * u ^ 2)) / u

def Dip (P : ℤ[X]) (S : ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ u ≤ 3 ∧ (realPoly P).eval (-u / S) < 0

/-- Strict log-concavity at every interior coefficient index. -/
def StrictLC (P : ℤ[X]) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i < P.natDegree → P.coeff (i-1) * P.coeff (i+1) < P.coeff i ^ 2

/-- Disjoint open brackets ordered from left to right, in either sign orientation. -/
def Grid (P : ℝ[X]) (d : ℕ) (cut : ℝ) : Prop :=
  ∃ l r : Fin d → ℝ, (∀ i, l i < r i ∧ r i ≤ cut ∧ P.eval (l i) * P.eval (r i) < 0) ∧
    ∀ i j, i < j → r i ≤ l j

/-- The deterministic inputs at one rank. The cutoff can vary with rank. -/
structure AtRank (P : ℤ[X]) (n : ℕ) (S ε : ℝ) : Prop where
  monic : P.Monic
  degree : P.natDegree = n - 1
  constant : P.coeff 0 = 1
  linear : 0 < a P S
  quadratic : |b P S - 1| ≤ ε
  small : ∀ u : ℝ, 0 < u → u ≤ 3 → |tail P S u| ≤ ε
  higher : ∀ i : ℕ, 2 ≤ i → i < P.natDegree → P.coeff (i-1) * P.coeff (i+1) < P.coeff i ^ 2
  brackets : ∃ c : ℝ, c < -3 / S ∧ 0 < (realPoly P).eval c ∧ Grid (realPoly P) (n-3) c

/-- Bounds at a single insertion. -/
structure Insertion (P Q : ℤ[X]) (S : ℝ) : Prop where
  linear : a Q S = a P S + 1/S
  quadratic : |b Q S - b P S| ≤ (1/S) / 10
  remainder : ∀ u : ℝ, 0 < u → u ≤ 3 → |tail Q S u - tail P S u| ≤ (1/S) / 2

variable {P : ℤ[X]} {n : ℕ} {S ε u : ℝ}

theorem realPoly_degree (P : ℤ[X]) : (realPoly P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) Int.cast_injective P

theorem at_zero (h : AtRank P n S ε) : (realPoly P).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, realPoly, coeff_map, h.constant, map_one]

theorem expand_eval (P : ℤ[X]) (S : ℝ) (hu : 0 < u) :
    (realPoly P).eval (-u / S) =
      1 - a P S * u + b P S * u ^ 2 + tail P S u * u := by
  rw [tail, div_mul_cancel₀ _ hu.ne']
  ring

theorem lc_iff (hn : 3 ≤ n) (hs : 0 < S) (h : AtRank P n S ε) :
    StrictLC P ↔ b P S < a P S ^ 2 := by
  have key : b P S < a P S ^ 2 ↔ P.coeff 2 < P.coeff 1 ^ 2 := by
    rw [a, b, div_pow, div_lt_div_iff_of_pos_right (by positivity : 0 < S ^ 2)]
    norm_cast
  rw [key]
  constructor
  · intro hl
    simpa [h.constant] using hl 1 (by decide) (by rw [h.degree]; omega)
  · intro hl i hi hd
    by_cases he : i = 1
    · subst i
      simpa [h.constant] using hl
    exact h.higher i (by omega) hd

end CubeCrossing
