import CubeCrossing.SeriesBound

/-! # From bounds on lattice losses to bounds on their generating functions -/

namespace CubeCrossing
open Real Finset

/-- Separate the first k terms and bound the remaining terms by the
corresponding fraction of the entire cube series. -/
private theorem loss_split {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (L : ℕ → ℝ) (hnn : ∀ m, 0 ≤ L m) {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m, k ≤ m → L m ≤ c * ((m:ℝ)+1)^n) :
    (∑' m, L m * z^m) ≤ (∑ m ∈ range k, L m * z^m) +
      c * ((Eulerian.A n).eval z / (1-z)^(n+1)) := by
  let first (m : ℕ) := if m < k then L m * z^m else 0
  have ha : HasSum first (∑ m ∈ range k, L m * z^m) := by
    have e : (∑ m ∈ range k, L m * z^m) = ∑ m ∈ range k, first m :=
      sum_congr rfl fun m hm => (if_pos (mem_range.mp hm)).symm
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun m hm => if_neg (mt mem_range.mpr hm)
  have hb := ha.add ((cube_series hn hz hz').mul_left c)
  have hle (m : ℕ) :
      L m * z^m ≤ first m + c * (((m:ℝ)+1)^n * z^m) := by
    unfold first
    split_ifs with hm
    · exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h m (by omega)) (by positivity)
  have hs : Summable (fun m : ℕ => L m * z^m) := by
    refine Summable.of_norm_bounded hb.summable ?_
    intro m
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn m) (pow_nonneg hz.le m))]
    exact hle m
  exact hasSum_le hle hs.hasSum hb

/-- The exceptional loss at the first dilation is removed before comparing
the two series. Multiplication by the denominator only decreases that term. -/
theorem coarse_loss {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (L : ℕ → ℝ) (hnn : ∀ m, 0 ≤ L m) (h0 : L 0 = 0)
    (hc : ∀ m, 2 ≤ m → L m ≤ (98/100:ℝ)^n * ((m:ℝ)+1)^n) :
    (1-z)^(n+1) * (∑' m, L m * z^m) - L 1 * z ≤ (98/100:ℝ)^n * (Eulerian.A n).eval z := by
  have ht := loss_split hn hz hz' L hnn (by positivity) hc
  rw [sum_range_succ, sum_range_one, h0, zero_mul, zero_add, pow_one] at ht
  have hp : 0 < (1-z)^(n+1) := pow_pos (sub_pos.mpr hz') _
  have h := mul_le_mul_of_nonneg_left ht hp.le
  rw [mul_add, mul_left_comm ((1-z)^(n+1)) ((98/100:ℝ)^n), mul_div_cancel₀ _ hp.ne'] at h
  have hw : (1-z)^(n+1) ≤ 1 := pow_le_one₀ (sub_pos.mpr hz').le (sub_le_self _ hz.le)
  have hd := mul_le_mul_of_nonneg_right hw (mul_nonneg (hnn 1) hz.le)
  linarith only [hd,h]

/-- On the central interval the first 500 terms are negligible, even
if one only bounds them by the whole lattice of the cube. -/
theorem fine_loss {n : ℕ} (hn : 1000000 ≤ n) {z : ℝ} (hz : 1/Real.exp ((n:ℝ)/4000) ≤ z) (hz' : z < 1)
    (L : ℕ → ℝ) (hnn : ∀ m, 0 ≤ L m) (hall : ∀ m, L m ≤ ((m:ℝ)+1)^n)
    (hf : ∀ m, 500 ≤ m → L m ≤ (61/100:ℝ)^n * ((m:ℝ)+1)^n) :
    (1-z)^(n+1) * (∑' m, L m * z^m) ≤ (62/100:ℝ)^n * (Eulerian.A n).eval z := by
  have hz₀ : 0 < z := lt_of_lt_of_le (by positivity) hz
  have ht := loss_split (by omega : 1 ≤ n) hz₀ hz' L hnn (by positivity) hf
  have he : ∑ m ∈ range 500, L m * z^m ≤ 500 * (500:ℝ)^n := by
    refine (sum_le_card_nsmul _ _ ((500:ℝ)^n) ?_).trans (by simp)
    intro m hm
    have h₁ : (m:ℝ)+1 ≤ 500 := by exact_mod_cast mem_range.mp hm
    have h₂ : z^m ≤ 1 := pow_le_one₀ hz₀.le hz'.le
    exact (mul_le_of_le_one_right (hnn m) h₂).trans
      ((hall m).trans (pow_le_pow_left₀ (by positivity) h₁ _))
  have hb := ht.trans ((add_le_add he le_rfl).trans (small_terms hn hz hz'))
  have hp : 0 < (1-z)^(n+1) := pow_pos (sub_pos.mpr hz') _
  have h := mul_le_mul_of_nonneg_left hb hp.le
  rwa [mul_left_comm ((1-z)^(n+1)) ((62/100:ℝ)^n), mul_div_cancel₀ _ hp.ne'] at h

/-- The polynomial factor in (7) is absorbed by halving the exponent. -/
theorem absorb_rate {n : ℕ} (hn : 1000000 ≤ n) :
    (n:ℝ) * (98/100:ℝ)^n ≤ exp (-(1/100:ℝ) * (n:ℝ)) := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n:ℝ) ≤ exp (n/100) := by
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (by positivity))
    nlinarith only [hn', mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) n)]
  have hq : (98/100:ℝ) ≤ exp (-(2/100)) :=
    le_trans (by norm_num) (one_sub_le_exp_neg _)
  refine (mul_le_mul hp (pow_le_pow_left₀ (by norm_num) hq n) (by positivity)
    (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  ring

end CubeCrossing
