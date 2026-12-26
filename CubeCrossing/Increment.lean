import CubeCrossing.Setup

/-!
# Finite bounds for one insertion

The changes in the second and third counts control the low coefficients.
After separating the cubic term, the remaining tails need only be bounded
for the two individual polynomials.
-/

noncomputable section
namespace CubeCrossing
open Polynomial

/-- The normalized remainder after removing the cubic term from `tail`. -/
def fourthTail (P : ℤ[X]) (S u : ℝ) : ℝ :=
  tail P S u + (P.coeff 3 : ℝ) * u ^ 2 / S ^ 3

/-- Exact coefficient identities and finite bounds for a single insertion.
The witnesses `d2` and `d3` are the changes in the counts at dilations 2 and 3. -/
structure InsertionData (P Q : ℤ[X]) (N : ℕ) (S B2 B3 : ℝ) : Prop where
  linear : (Q.coeff 1 : ℝ) - P.coeff 1 = 1
  increments : ∃ d2 d3 : ℝ, |d2| ≤ B2 ∧ |d3| ≤ B3 ∧
    (Q.coeff 2 : ℝ) - P.coeff 2 = d2 - N ∧
    (Q.coeff 3 : ℝ) - P.coeff 3 = d3 - N * d2 + N.choose 2
  quadratic : B2 + N ≤ S / 10
  cubic : B3 + N * B2 + N.choose 2 ≤ S ^ 2 / 36
  left : ∀ u : ℝ, 0 < u → u ≤ 3 → |fourthTail P S u| ≤ (1 / S) / 8
  right : ∀ u : ℝ, 0 < u → u ≤ 3 → |fourthTail Q S u| ≤ (1 / S) / 8

private lemma cubic_bound {d S u : ℝ} (hd : |d| ≤ S ^ 2 / 36) (hs : 0 < S)
    (hu : 0 < u) (hu3 : u ≤ 3) : |d * u ^ 2 / S ^ 3| ≤ (1 / S) / 4 := by
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos (pow_pos hs 3)]
  calc
    _ ≤ (S ^ 2 / 36) * 9 / S ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hd (by nlinarith) (sq_nonneg _) (by positivity)
    _ = _ := by
      field_simp
      ring

/-- The cubic change costs at most `1 / (4 * S)`, as do the two tails together. -/
theorem InsertionData.toInsertion {P Q : ℤ[X]} {N : ℕ} {S B2 B3 : ℝ}
    (data : InsertionData P Q N S B2 B3) (hs : 0 < S) : Insertion P Q S := by
  obtain ⟨d2, d3, hd2, hd3, h2, h3⟩ := data.increments
  have hN : 0 ≤ (N : ℝ) := by positivity
  constructor
  · rw [a, a, ← add_div, sub_eq_iff_eq_add'.mp data.linear]
  · rw [b, b, ← sub_div, h2, abs_div, abs_of_nonneg (sq_nonneg S)]
    calc
      _ ≤ (S / 10) / S ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        refine (abs_sub _ _).trans (le_trans ?_ data.quadratic)
        rw [abs_of_nonneg hN]
        exact add_le_add hd2 le_rfl
      _ = _ := by field_simp
  · intro u hu hu3
    have hd : |(Q.coeff 3 : ℝ) - P.coeff 3| ≤ S ^ 2 / 36 := by
      rw [h3]
      refine (abs_add_le _ _).trans (le_trans ?_ data.cubic)
      rw [abs_of_nonneg (by positivity : 0 ≤ (N.choose 2 : ℝ))]
      refine add_le_add ((abs_sub _ _).trans (add_le_add hd3 ?_)) le_rfl
      rw [abs_mul, abs_of_nonneg hN]
      exact mul_le_mul_of_nonneg_left hd2 hN
    rw [show tail Q S u - tail P S u = fourthTail Q S u - fourthTail P S u -
      ((Q.coeff 3 : ℝ) - P.coeff 3) * u ^ 2 / S ^ 3 by
        unfold fourthTail
        ring]
    calc
      _ ≤ ((1 / S) / 8 + (1 / S) / 8) + (1 / S) / 4 :=
        (abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (data.right u hu hu3) (data.left u hu hu3)))
          (cubic_bound hd hs hu hu3))
      _ = _ := by ring

end CubeCrossing
