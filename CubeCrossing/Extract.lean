import CubeCrossing.Packaging
import CubeCrossing.Peak
import CubeCrossing.HullGrid
import CubeCrossing.SeriesLoss

/-! # Recovering the coefficient and grid estimates

The degree enumerator has nonnegative coefficients. At the peak
of a weighted Eulerian term we can bound a single degree directly.
For upper indices we use the complementary degree at the reflected peak.
-/

namespace CubeCrossing.Cone
noncomputable section
open Polynomial Finset Eulerian Real

def mirror (n : ℕ) {ι : Type} (d : ι → ℕ) (a : ι) := n-1-d a

variable {n : ℕ} {ι : Type} [Finite ι] (d : ι → ℕ) {P : ℝ[X]}

theorem enum_nonneg (i : ℕ) : 0 ≤ (enumerator d).coeff i := by
  letI := Fintype.ofFinite ι
  rw [enumerator_coeff]
  apply sum_nonneg
  intro a _
  split <;> norm_num

private theorem enum_term (i : ℕ) {z : ℝ} (hz : 0 < z) :
    (enumerator d).coeff i * z^i ≤ (enumerator d).eval z := by
  letI := Fintype.ofFinite ι
  rw [enumerator_coeff, sum_mul, enumerator_eval]
  apply sum_le_sum
  intro a _
  by_cases h : d a = i
  · simp [h]
  · simp only [if_neg h,zero_mul]
    positivity

private theorem enum_term_sub {i : ℕ} (hi : i ≠ 1) {z : ℝ} (hz : 0 < z) :
    (enumerator d).coeff i * z^i ≤
      (enumerator d).eval z - (enumerator d).coeff 1 * z := by
  letI := Fintype.ofFinite ι
  rw [le_sub_iff_add_le, enumerator_coeff, enumerator_coeff, sum_mul, sum_mul,
      ← sum_add_distrib, enumerator_eval]
  apply sum_le_sum
  intro a _
  by_cases h : d a = i
  · simp [h,hi]
  by_cases h' : d a = 1
  · simp [h',Ne.symm hi]
  simp only [if_neg h,if_neg h',zero_mul,add_zero]
  positivity

theorem mirror_coeff (hd : ∀ a, d a < n) {i : ℕ} (hi : i < n) :
    (enumerator (mirror n d)).coeff (n-1-i) = (enumerator d).coeff i := by
  letI := Fintype.ofFinite ι
  rw [enumerator_coeff,enumerator_coeff]
  apply sum_congr rfl
  intro a _
  have := hd a
  simp only [show mirror n d a = n-1-i ↔ d a = i by unfold mirror; omega]

private theorem extracted_term {j : ℕ} {c : ℝ} (hn : 1 ≤ n) (hj : j < n)
    (half : 2*j ≤ n-1) (hb : ∀ z : ℝ, 0 < z → z ≤ 1 →
      c * z^j ≤ (98/100:ℝ)^n * (A n).eval z) :
    c ≤ ((n:ℝ) * (98/100:ℝ)^n) * (A n).coeff j := by
  obtain ⟨z,hz,hz',h⟩ := peak hn hj half
  apply le_of_mul_le_mul_right _ (pow_pos hz j)
  refine ((hb z hz hz').trans (mul_le_mul_of_nonneg_left h (by positivity))).trans_eq ?_
  ring

variable (hn : 1000000 ≤ n) (hd : ∀ a, d a < n) (eq : enumerator d = A n - P)
    (h5 : ∀ z : ℝ, 0 < z → z ≤ 1 →
      (enumerator d).eval z - (enumerator d).coeff 1 * z ≤ (98/100:ℝ)^n * (A n).eval z ∧
      (enumerator (mirror n d)).eval z ≤ (98/100:ℝ)^n * (A n).eval z)
    (h6 : ∀ z : ℝ, 1/Real.exp ((n:ℝ)/4000) ≤ z → z ≤ 1 →
      (enumerator d).eval z ≤ (62/100:ℝ)^n * (A n).eval z ∧
      (enumerator (mirror n d)).eval z ≤ (62/100:ℝ)^n * (A n).eval z)

include hn hd eq h5 in
private theorem bound_except_one {i : ℕ} (hi : i ≠ 1) (hi' : i < n) :
    0 ≤ 1 - P.coeff i / (A n).coeff i ∧
      1 - P.coeff i / (A n).coeff i ≤ (n:ℝ) * (98/100:ℝ)^n := by
  have hn' : 1 ≤ n := by omega
  have hp := A_coeff_pos hn' i hi'
  have hid : 1 - P.coeff i / (A n).coeff i = (enumerator d).coeff i / (A n).coeff i := by
    rw [eq,coeff_sub,sub_div,div_self hp.ne']
  rw [hid, div_le_iff₀ hp]
  refine ⟨div_nonneg (enum_nonneg d i) hp.le, ?_⟩
  by_cases half : 2*i ≤ n-1
  · exact extracted_term hn' hi' half (fun z hz hz' =>
      (enum_term_sub d hi hz).trans (h5 z hz hz').1)
  rw [← mirror_coeff d hd hi', ← coeff_mirror hn' hi']
  exact extracted_term hn' (by omega) (by omega)
    (fun z hz hz' => (enum_term _ _ hz).trans (h5 z hz hz').2)

include hn hd eq h5 in
/-- Estimate (7), with a concrete exponential rate and the original factor n. -/
theorem coefficient_bound {i : ℕ} (hi : 2 ≤ i) (hi' : i < n) :
    0 ≤ 1 - P.coeff i / (A n).coeff i ∧
      1 - P.coeff i / (A n).coeff i ≤ (n:ℝ) * (98/100:ℝ)^n :=
  bound_except_one d hn hd eq h5 (by omega) hi'

include hd in
theorem mirror_eval {z : ℝ} (hz : 0 < z) :
    (enumerator d).eval z = z^(n-1) * (enumerator (mirror n d)).eval (1/z) := by
  letI := Fintype.ofFinite ι
  rw [enumerator_eval,enumerator_eval,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  have h : z^(n-1) = z^(d a) * z^(mirror n d a) := by
    rw [← pow_add]
    congr 1
    have := hd a
    unfold mirror
    omega
  rw [h, div_pow, one_pow, ← mul_div_assoc, mul_one, mul_div_cancel_right₀ _ (by positivity)]

private theorem enum_abs {z : ℝ} (hz : 0 < z) :
    |(enumerator d).eval (-z)| ≤ (enumerator d).eval z := by
  letI := Fintype.ofFinite ι
  rw [enumerator_eval,enumerator_eval]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl (fun i _ => by rw [abs_pow,abs_neg,abs_of_pos hz])

include hn hd eq h6 in
/-- The absolute error estimate holds throughout the interval |log z| ≤ n/4000, including the
reflected half of the grid. -/
theorem central_error {z : ℝ} (hz : 1/Real.exp ((n:ℝ)/4000) ≤ z) (hz' : z ≤ exp ((n:ℝ)/4000)) :
    |P.eval (-z) - (A n).eval (-z)| ≤ (62/100:ℝ)^n * (A n).eval z := by
  have hz₀ : 0 < z := lt_of_lt_of_le (by positivity) hz
  rw [abs_sub_comm, ← eval_sub, ← eq]
  apply (enum_abs d hz₀).trans
  by_cases h : z ≤ 1
  · exact (h6 z hz h).1
  have hr : 1/Real.exp ((n:ℝ)/4000) ≤ 1/z := one_div_le_one_div_of_le hz₀ hz'
  have hr' : 1/z ≤ 1 := (div_le_one hz₀).mpr (le_of_not_ge h)
  rw [mirror_eval d hd hz₀,reciprocal (by omega : 1 ≤ n) hz₀.ne', mul_left_comm ((62/100:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (h6 _ hr hr').2 (by positivity)

include hn hd eq h5 h6 in
/-- Supply both error fields of the grid argument from (5) and (6). -/
theorem extract : Deficits P n (1/100) ((n:ℝ)/4000) := by
  constructor
  · intro j _ _ hj
    obtain ⟨hl,hu⟩ := abs_le.mp hj
    apply central_error d hn hd eq h6
    · rw [z, one_div, ← exp_neg, exp_le_exp]
      exact neg_le_neg hu
    · rw [z, exp_le_exp]
      linarith
  · intro i hi hi'
    obtain ⟨hl,hu⟩ := bound_except_one d hn hd eq h5 hi' hi
    rw [abs_sub_comm, abs_of_nonneg hl]
    exact hu.trans (absorb_rate hn)

end
end CubeCrossing.Cone
