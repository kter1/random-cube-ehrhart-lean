import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cotangent grid for the Eulerian sign lemma -/

namespace CubeCrossing.Eulerian
noncomputable section
open Real

/-- Angle of the j-th grid point with denominator `n + 1`. -/
def angle (n j : ℕ) : ℝ := π * j / ((n : ℝ) + 1)

/-- The real logarithmic coordinate of a grid point. -/
def node (n j : ℕ) : ℝ := π * Real.cot (angle n j)

theorem angle_pos {n j : ℕ} (hj : 1 ≤ j) : 0 < angle n j := by
  unfold angle
  positivity

theorem angle_lt_pi {n j : ℕ} (hj : j ≤ n) : angle n j < π := by
  unfold angle
  rw [div_lt_iff₀ (by positivity), mul_lt_mul_iff_of_pos_left pi_pos]
  exact_mod_cast Nat.lt_succ_of_le hj

/-- The logarithmic coordinates decrease strictly on the whole grid. -/
theorem node_anti {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    node n j < node n i := by
  have hi₀ := angle_pos (n := n) hi
  have hjπ := angle_lt_pi hj
  have hlt : angle n i < angle n j := by
    unfold angle
    gcongr
  have hsi := sin_pos_of_pos_of_lt_pi hi₀ (hlt.trans hjπ)
  have hsj := sin_pos_of_pos_of_lt_pi (hi₀.trans hlt) hjπ
  have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith)
  rw [sin_sub] at h
  rw [node, node, mul_lt_mul_iff_of_pos_left pi_pos, cot_eq_cos_div_sin,
    cot_eq_cos_div_sin, div_lt_div_iff₀ hsj hsi]
  linarith

theorem node_reflect {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    node n (n + 1 - j) = -node n j := by
  have hN : 0 < (n : ℝ) + 1 := add_pos (Nat.cast_pos.mpr (hj.trans hjn)) one_pos
  have h : angle n (n + 1 - j) = π - angle n j := by
    simp only [angle, Nat.cast_sub (show j ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one]
    rw [div_eq_iff hN.ne', sub_mul, div_mul_cancel₀ _ hN.ne', mul_sub]
  rw [node, node, h, cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub,
    neg_div, mul_neg]

/-- At an end point, the cotangent estimate confines the node to an interval of length `1/j`. -/
theorem end_node {n j : ℕ} (hn : 3 ≤ n) (hj : 1 ≤ j) (h : 9 * j ^ 2 ≤ n) :
    (n : ℝ) / j ≤ node n j ∧ node n j ≤ ((n : ℝ) + 1) / j := by
  have hj₀ : (0 : ℝ) < j := by positivity
  have hθ := angle_pos (n := n) hj
  have hhalf : angle n j < π / 2 := by
    have h2 : 2 * j < n + 1 := by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) j
      omega
    unfold angle
    rw [div_lt_div_iff₀ (by positivity) (by norm_num), mul_right_comm, mul_assoc,
      mul_lt_mul_iff_of_pos_left pi_pos]
    exact_mod_cast h2
  constructor
  · have hc : (n : ℝ) / (n + 1) ≤ cos (angle n j) := by
      apply le_trans _ one_sub_sq_div_two_le_cos
      have hp : π ^ 2 ≤ 16 := by nlinarith [pi_pos, pi_le_four]
      have hh : 9 * (j : ℝ) ^ 2 ≤ n := by exact_mod_cast h
      unfold angle
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (j : ℝ))]
    have hs := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
    rw [node, cot_eq_cos_div_sin, ← mul_div_assoc, div_le_div_iff₀ hj₀ hs]
    calc
      _ ≤ n * angle n j := mul_le_mul_of_nonneg_left (sin_le hθ.le) (by positivity)
      _ = π * ((n : ℝ) / (n + 1)) * j := by unfold angle; ring
      _ ≤ _ := by gcongr
  · have ht := one_div_le_one_div_of_le hθ (le_tan hθ.le hhalf)
    rw [tan_eq_sin_div_cos, one_div, inv_div] at ht
    rw [node, cot_eq_cos_div_sin]
    refine (mul_le_mul_of_nonneg_left ht pi_pos.le).trans_eq ?_
    unfold angle
    field_simp

/-- The triple-angle formula gives the common endpoint of the two chord estimates. -/
private theorem sin_ninth : 1 / 3 < sin (π / 9) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (x := π / 9) (by positivity) (by linarith [pi_pos])
  have h : 23 / 27 < sin (π / 3) := by
    have := sin_nonneg_of_nonneg_of_le_pi (x := π / 3) (by positivity) (by linarith [pi_pos])
    nlinarith [sq_sin_pi_div_three]
  rw [show π / 3 = 3 * (π / 9) by ring, sin_three_mul] at h
  by_contra! he
  have ha : 0 ≤ 3 - 4 * (sin (π / 9) ^ 2 + sin (π / 9) / 3 + 1 / 9) := by
    nlinarith
  linarith only [h, mul_nonneg (sub_nonneg.mpr he) ha]

/-- Join the sine values at 0, π/9 and π/2 by chords. On the second interval
the chord dominates the tangent line to `√t` at `1/9`. -/
private theorem sin_sq_chords {t : ℝ} (ht : 0 < t) (hh : t ≤ 1 / 2) :
    min (9 * t ^ 2) t < sin (π * t) ^ 2 := by
  have hs := strictConcaveOn_sin_Icc.concaveOn
  have h9 : π / 9 ∈ Set.Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  rcases le_or_gt t (1 / 9) with ht' | ht'
  · have hc := hs.2 ⟨le_rfl, pi_pos.le⟩ h9 (show 0 ≤ 1 - 9 * t by linarith)
      (show 0 ≤ 9 * t by positivity) (by ring)
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add,
      show 9 * t * (π / 9) = π * t by ring] at hc
    have h : 3 * t < sin (π * t) := by
      linarith only [hc, mul_lt_mul_of_pos_left sin_ninth ht]
    refine (min_le_left _ _).trans_lt ?_
    linarith only [pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)]
  · have ha : 0 ≤ (9 - 18 * t) / 7 := by linarith
    have hb : 0 ≤ (18 * t - 2) / 7 := by linarith
    have hc := hs.2 h9 ⟨pi_div_two_pos.le, half_le_self pi_pos.le⟩ ha hb (by ring)
    simp only [smul_eq_mul, sin_pi_div_two, mul_one,
      show (9 - 18 * t) / 7 * (π / 9) + (18 * t - 2) / 7 * (π / 2) = π * t by ring] at hc
    have h : 1 / 6 + 3 / 2 * t < sin (π * t) := by
      linarith only [hc, ht', mul_le_mul_of_nonneg_left sin_ninth.le ha]
    refine (min_le_right _ _).trans_lt ?_
    linarith only [pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0),
      sq_nonneg (1 / 6 - 3 / 2 * t)]

/-- Central grid bound for the relative odd-pole error in (C.4). -/
theorem central_node {n j : ℕ} (hn : 3 ≤ n) (hj : 1 ≤ j) (hh : 2 * j ≤ n + 1)
    (h : n + 1 ≤ 9 * j ^ 2) :
    node n j ^ 2 + π ^ 2 < ((n : ℝ) + 1) * π ^ 2 := by
  have hs : 1 / ((n : ℝ) + 1) < sin (angle n j) ^ 2 := by
    rw [angle, mul_div_assoc]
    refine lt_of_le_of_lt (le_min ?_ ?_) (sin_sq_chords (by positivity) ?_)
    · field_simp
      exact_mod_cast h
    · field_simp
      exact_mod_cast hj
    · field_simp
      rw [mul_comm]
      exact_mod_cast hh
  have hsi := sin_pos_of_pos_of_lt_pi (angle_pos (n := n) hj) (angle_lt_pi (by omega))
  rw [div_lt_iff₀ (by positivity)] at hs
  rw [node, cot_eq_cos_div_sin, mul_pow, div_pow]
  field_simp
  linarith only [cos_sq_add_sin_sq (angle n j), hs]

end
end CubeCrossing.Eulerian
