import CubeCrossing.Hulls
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt

/-! # Asymptotic locations of the two crossing ranks -/

namespace CubeCrossing
open Filter Topology

/-- The shift from the linear coefficient to the rank vanishes at the cube scale. -/
private theorem shift_limit (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) / (Real.sqrt 3) ^ n) atTop (𝓝 0) := by
  have h : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hn := tendsto_pow_const_div_const_pow_of_one_lt 1 h
  have hk := (tendsto_const_nhds (x := (k : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt h)
  simpa [add_div] using hn.add hk

/-- Eventual deterministic rank bounds with vanishing error give both normalized limits. -/
theorem rank_limits {i j : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, RankLocation n ((Real.sqrt 3) ^ n) (ε n) (i n) (j n)) :
    Tendsto (fun n ↦ (i n : ℝ) / (Real.sqrt 3) ^ n) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (j n : ℝ) / (Real.sqrt 3) ^ n) atTop (𝓝 2) := by
  have lo₁ := (hε.const_sub 1).add (shift_limit 1)
  have hi₁ := (hε.const_add 1).add (shift_limit 2)
  have lo₂ := ((hε.const_mul 4).const_sub 2).add (shift_limit 1)
  have hi₂ := ((hε.const_mul 2).const_add 2).add (shift_limit 2)
  simp only [mul_zero, sub_zero, add_zero] at lo₁ hi₁ lo₂ hi₂
  exact ⟨lo₁.squeeze' hi₁ (h.mono fun _ hn ↦ hn.first_lower.le) (h.mono fun _ hn ↦ hn.first_upper),
    lo₂.squeeze' hi₂ (h.mono fun _ hn ↦ hn.second_lower.le) (h.mono fun _ hn ↦ hn.second_upper)⟩

end CubeCrossing
