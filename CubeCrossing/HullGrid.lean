import CubeCrossing.Perturbation
import CubeCrossing.Clearance
import CubeCrossing.Linear
import CubeCrossing.Quadratic

/-! # From the two deficit bounds in Part A to the truncated grid -/

namespace CubeCrossing.Eulerian
noncomputable section
open Polynomial Real

/-- Take R = log n as in Part A, or any width satisfying these inequalities. -/
structure Window (n : ℕ) (γ R : ℝ) : Prop where
  rate : 0 < γ
  cap : γ ≤ 1/100
  size : 6 ≤ γ * (n:ℝ)
  width : 0 ≤ R
  wide : 2*π^2 ≤ γ*R^2

/-- The form of (6) needed at the central nodes and (7) away from index one.
The polynomial may have a large linear deficit. -/
structure Deficits (P : ℝ[X]) (n : ℕ) (γ R : ℝ) : Prop where
  central : ∀ j : ℕ, 3 ≤ j → j ≤ n → |node n j| ≤ R →
    |P.eval (-z n j) - (A n).eval (-z n j)| ≤ (62/100:ℝ)^n * (A n).eval (z n j)
  coeff : ∀ i : ℕ, i < n → i ≠ 1 →
    |P.coeff i / (A n).coeff i - 1| ≤ exp (-γ * (n:ℝ))

variable {P : ℝ[X]} {n j : ℕ} {γ R : ℝ}

theorem hull_sign (hn : 512 ≤ n) (hd : P.natDegree ≤ n-1) (hw : Window n γ R)
    (hl : |P.coeff 1 - (A n).coeff 1| ≤ (2:ℝ)^n)
    (h : Deficits P n γ R) (hj : 3 ≤ j) (hjn : j ≤ n) :
    0 < (-1:ℝ)^(j-1) * P.eval (-z n j) := by
  have hn' : 1 ≤ n := by omega
  have hz : 0 < z n j := exp_pos _
  have ha := eval_pos hn' hz
  rcases le_or_gt |node n j| R with hx | hx
  · apply transfer_sign hn' (sign_uniform (by omega) (by omega) hjn)
    exact (h.central j hj hjn hx).trans_lt
      (mul_lt_mul_of_pos_right (central_clearance hn) ha)
  have hx' : node n j ≠ 0 := abs_pos.mp (hw.width.trans_lt hx)
  apply transfer_sign hn' (sign_local (by omega) (by omega) hjn hx')
  have hl' : |P.coeff 1 - (A n).coeff 1| * z n j ≤ (99/100:ℝ)^n * (A n).eval (z n j) :=
    (mul_le_mul_of_nonneg_right hl hz.le).trans ((linear_error hn hj hjn).trans
      (mul_le_mul_of_nonneg_left (eval_quadratic hn hz) (by positivity)))
  refine (eval_close_except_linear hn' hd hz (exp_pos _) h.coeff).trans_lt ?_
  refine (add_le_add le_rfl hl').trans_lt ?_
  rw [← add_mul]
  exact mul_lt_mul_of_pos_right (outer_clearance hn hw.rate hw.cap hw.size hw.width hw.wide hx) ha

theorem hull_grid (hn : 512 ≤ n) (hd : P.natDegree ≤ n-1) (hw : Window n γ R)
    (hl : |P.coeff 1 - (A n).coeff 1| ≤ (2:ℝ)^n)
    (h : Deficits P n γ R) :
    0 < P.eval (-z n 3) ∧ Grid P (n-3) (-z n 3) :=
  third_grid (by omega) (fun _ => hull_sign hn hd hw hl h)

end
end CubeCrossing.Eulerian
