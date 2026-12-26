import CubeCrossing.Angles
import CubeCrossing.Poles

/-! # Phase of the nearest pair of odd poles -/

namespace CubeCrossing.Eulerian
open Real
open scoped ComplexConjugate

private theorem polar_node {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (node n j : ℂ) + π * Complex.I =
      (√(node n j ^ 2 + π ^ 2) : ℝ) * Complex.exp (angle n j * Complex.I) := by
  have hs := sin_pos_of_pos_of_lt_pi (angle_pos hj) (angle_lt_pi hjn)
  have hr : √(node n j ^ 2 + π ^ 2) = π / sin (angle n j) := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), node, cot_eq_cos_div_sin]
    field_simp
    exact cos_sq_add_sin_sq _
  have hx : π / sin (angle n j) * cos (angle n j) = node n j := by
    rw [node, cot_eq_cos_div_sin]
    ring
  rw [hr, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hx, div_mul_cancel₀ _ hs.ne']

/-- The angular coordinate gives an integral multiple of π after raising to `n+1`. -/
private theorem node_pow {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ((node n j : ℂ) + π * Complex.I) ^ (n + 1) =
      (((√(node n j ^ 2 + π ^ 2)) ^ (n + 1) * (-1) ^ j : ℝ) : ℂ) := by
  have hm : ((n + 1 : ℕ) : ℂ) * (angle n j : ℂ) = j * (π : ℂ) := by
    have hr : ((n + 1 : ℕ) : ℝ) * angle n j = j * π := by
      rw [angle, Nat.cast_add_one]
      field_simp
    exact_mod_cast hr
  rw [polar_node hj hjn, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, hm, mul_assoc,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  push_cast
  rfl

/-- The two nearest odd poles add with sign `(-1)^j` at a grid point. -/
theorem phase {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (-1 : ℝ) ^ j * (pole (n + 1) (node n j) 1 0 + pole (n + 1) (node n j) 1 (-1)).re =
      2 / (√(node n j ^ 2 + π ^ 2)) ^ (n + 1) := by
  have hp := node_pow hj hjn
  have hm := congrArg (conj : ℂ → ℂ) hp
  simp only [map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← sub_eq_add_neg] at hm
  have hsum : pole (n + 1) (node n j) 1 0 + pole (n + 1) (node n j) 1 (-1) =
      ((2 / ((√(node n j ^ 2 + π ^ 2)) ^ (n + 1) * (-1) ^ j) : ℝ) : ℂ) := by
    norm_num [pole, hp, hm]
    ring
  rw [hsum, Complex.ofReal_re]
  field_simp

end CubeCrossing.Eulerian
