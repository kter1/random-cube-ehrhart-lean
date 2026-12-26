import CubeCrossing.Endpoints

/-! # Explicit decay of the simultaneous coverage error at the first rank -/

namespace CubeCrossing.RandomHull
open Real

/-- Union bound over faces and their candidate separating witnesses. -/
noncomputable def failureBound (n k : ℕ) (μ : ℝ) : ℝ :=
  (3 : ℝ)^n * ((2 : ℝ)^k)^(k+1) * exp (-(μ * 2^k / (2 * 2^n)))

theorem firstRank_valid {n : ℕ} (hn : 4096 ≤ n) : firstRank n ≤ 2^n := by
  have hs := start_large hn
  have hf := finish_large (n := n) (by omega)
  have hp : 0 < scale n := by unfold scale; positivity
  rw [div_le_iff₀ hp] at hs
  rw [le_div_iff₀ hp] at hf
  have h : (firstRank n : ℝ) ≤ ((2^n : ℕ) : ℝ) := by linarith only [hs, hf, hp]
  exact_mod_cast h

/-- At the first rank, the miss exponent is exactly n³/2. Counting all
candidate witnesses costs at most n² + 3n in the exponent. -/
theorem initial_rate {n : ℕ} (hn : 4096 ≤ n) :
    failureBound n (cutoff n) (firstRank n) ≤ exp (-((n : ℝ)^3 / 4)) := by
  have hk : cutoff n ≤ n := by unfold cutoff; omega
  have hr : (firstRank n : ℝ) * 2^(cutoff n) / (2 * 2^n) = (n : ℝ)^3 / 2 := by
    unfold firstRank
    push_cast
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    field_simp
  have h₃ : (3 : ℝ) ≤ exp 2 := by linarith only [add_one_le_exp (2 : ℝ)]
  have h₂ : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1 : ℝ)]
  have hw : ((2:ℝ)^(cutoff n))^(cutoff n + 1) ≤ ((2:ℝ)^n)^(n+1) := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hk (by omega))
  rw [failureBound, hr]
  calc
    _ ≤ (3:ℝ)^n * ((2:ℝ)^n)^(n+1) * exp (-((n : ℝ)^3 / 2)) := by gcongr
    _ ≤ (exp 2)^n * ((exp 1)^n)^(n+1) * exp (-((n : ℝ)^3 / 2)) := by gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add,
        exp_le_exp, Nat.cast_add_one]
      have hn' : (4096 : ℝ) ≤ n := by exact_mod_cast hn
      have hn₂ : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
      linarith only [hn₂, mul_le_mul_of_nonneg_right hn' (sq_nonneg (n : ℝ)),
        sq_nonneg (n : ℝ)]

end CubeCrossing.RandomHull
