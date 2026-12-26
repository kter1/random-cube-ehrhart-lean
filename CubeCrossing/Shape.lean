import CubeCrossing.Extract
import CubeCrossing.Theorem
import CubeCrossing.Quadratic

/-! # Coefficient shape and the normalized quadratic coefficient

The exponential error leaves room for the strict comparison at every
index from two onward. Its only use at the preceding index one is
replaced by the upper bound on that coefficient.
-/

namespace CubeCrossing
open Polynomial Eulerian Real

private theorem exp_error {x : ℝ} (hx : 1000000 ≤ x) :
    exp (-(1/100:ℝ) * x) ≤ 1/(4*x) := by
  have h : 4*x ≤ exp (x/100) := by
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (by linarith : 0 ≤ x/100))
    nlinarith only [hx, mul_le_mul_of_nonneg_right hx (show 0 ≤ x by linarith)]
  rw [show -(1/100:ℝ)*x = -(x/100) by ring, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) h

private theorem deficit_small {e p x : ℝ} (hx : 1000000 ≤ x) (he : 0 < e)
    (h : |p / e - 1| ≤ exp (-(1/100:ℝ) * x)) :
    0 < p ∧ 4*x*(e-p) ≤ e := by
  have hh := (abs_le.mp (h.trans (exp_error hx))).1
  have hq : 1 - p/e ≤ 1/(4*x) := by linarith
  have hs : 4*x*(e-p) ≤ e := by
    rw [← div_self he.ne', ← sub_div, div_le_div_iff₀ he (by linarith)] at hq
    rw [div_self he.ne', one_mul] at hq
    linarith only [hq]
  refine ⟨?_,hs⟩
  by_contra! h0
  linarith only [hs, he, mul_le_mul_of_nonneg_right hx he.le,
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by linarith) h0]

private theorem quadratic_gap {n : ℕ} (hn : 32 ≤ n) :
    4 * (n:ℝ) * (n+1) * 2^n ≤ (3:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    rw [Nat.cast_add_one, pow_succ (2:ℝ), pow_succ (3:ℝ)]
    have low := mul_le_mul_of_nonneg_right h (show 0 ≤ ((n:ℝ)+1)*2^n by positivity)
    linarith only [ih,low]

private theorem quadratic_comparison {n : ℕ} (hn : 32 ≤ n) :
    (A n).coeff 2 ≤ (3:ℝ)^n ∧ 4 * (n:ℝ) * ((3:ℝ)^n - (A n).coeff 2) ≤ (3:ℝ)^n := by
  have hn2 : (n:ℝ) ≤ (2:ℝ)^n := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n
    norm_num at h
    linarith
  rw [A_quadratic]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hn2 (show 0 ≤ (n:ℝ)+1 by positivity),
      show 0 ≤ (n:ℝ)*(n+1) by positivity]
  · linarith only [quadratic_gap hn,show 0 ≤ (n:ℝ)^2*(n+1) by positivity]

private theorem strict_margin {x e p : ℝ} (hx : 0 < x) (he : 0 < e)
    (h : 4*x*(e-p) ≤ e) : (x-1)*e^2 < x*p^2 := by
  linarith only [mul_le_mul_of_nonneg_right h he.le,
    mul_nonneg hx.le (sq_nonneg (e-p)), sq_pos_of_pos he]

/-- Transfer the row margin and the quadratic estimate to a covered numerator. -/
theorem shape_of_deficits {R : ℝ} {n : ℕ} {P : ℤ[X]} (hn : 1000000 ≤ n)
    (hd : P.natDegree = n-1) (hl : 0 ≤ P.coeff 1)
    (hu : ∀ i : ℕ, (realPoly P).coeff i ≤ (A n).coeff i)
    (h : Deficits (realPoly P) n (1/100) R) :
    |b P (scale n) - 1| ≤ 1/(n:ℝ) ∧
    (∀ i : ℕ, 2 ≤ i → i < P.natDegree →
      P.coeff (i-1) * P.coeff (i+1) < P.coeff i ^ 2) ∧
    (∀ i : ℕ, 3 ≤ i → i < n → |(realPoly P).coeff i| ≤ (A n).coeff i) := by
  have hn' : 1 ≤ n := by omega
  have hnℝ : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have cast (i : ℕ) : (realPoly P).coeff i = (P.coeff i:ℝ) := by rw [realPoly, coeff_map]; rfl
  have small (i : ℕ) (hi : 2 ≤ i) (hi' : i < n) :
      0 < (realPoly P).coeff i ∧
      4 * (n:ℝ) * ((A n).coeff i - (realPoly P).coeff i) ≤ (A n).coeff i :=
    deficit_small hnℝ (A_coeff_pos hn' i hi') (h.coeff i hi' (by omega))
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h2,h2'⟩ := quadratic_comparison (by omega : 32 ≤ n)
    have herr := (small 2 le_rfl (by omega)).2
    have hs : scale n ^ 2 = (3:ℝ)^n := by
      rw [scale, ← pow_mul, mul_comm n 2, pow_mul, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rw [b,hs, ← cast]
    have he := (div_le_one (show 0 < (3:ℝ)^n by positivity)).mpr ((hu 2).trans h2)
    rw [abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
    have hid : (1:ℝ) - (realPoly P).coeff 2 / (3:ℝ)^n =
        ((3:ℝ)^n - (realPoly P).coeff 2) / (3:ℝ)^n := by
      rw [sub_div, div_self (by positivity)]
    rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h2,h2',herr,show 0 < (3:ℝ)^n by positivity]
  · intro i hi hi'
    rw [hd] at hi'
    have hl' : 0 ≤ (realPoly P).coeff (i-1) := by
      rcases (show 1 ≤ i-1 by omega).eq_or_lt with h1 | h1
      · rw [← h1]
        rw [cast]
        exact_mod_cast hl
      exact (small (i-1) (by omega) (by omega)).1.le
    have hr' := (small (i+1) (by omega) (by omega)).1
    have hs := strict_margin (by positivity : 0 < (n:ℝ)) (A_coeff_pos hn' i (by omega))
      (small i hi (by omega)).2
    have he : (realPoly P).coeff (i-1) * (realPoly P).coeff (i+1) <
        (realPoly P).coeff i ^ 2 := by
      have hprod := mul_le_mul (hu (i-1)) (hu (i+1)) hr'.le (hl'.trans (hu _))
      exact hprod.trans_lt (lt_of_mul_lt_mul_left
        ((row_margin hn' (by omega : 1 ≤ i) (by omega)).trans_lt hs) (by positivity))
    simp only [cast] at he
    exact_mod_cast he
  · intro i hi hi'
    rw [abs_of_pos (small i (by omega) hi').1]
    exact hu i

end CubeCrossing
