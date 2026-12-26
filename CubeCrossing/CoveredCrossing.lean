import CubeCrossing.Deficit
import CubeCrossing.Effective
import CubeCrossing.Shape
import CubeCrossing.TailEstimates
import CubeCrossing.Limits

/-! # One crossing from initial face-center coverage

The only data needed from the chain are its initial size, binary vertices,
coverage of the specified face centers, and one fresh vertex at every step.
The estimates are uniform over all such chains.
-/

namespace CubeCrossing
noncomputable section
open Polynomial Real Filter Topology

variable {n : ℕ} {B : Finset (Point n)}

/-- The lower-dimensional convention never applies on the observed interval.
Every prefix has the cube center in its interior and the full counting series. -/
theorem Growth.prefix_series {A : ℕ → Finset (Point n)} (hn : 1 ≤ n)
    (g : Growth A (cutoff n) (firstRank n) (2^n)) {m : ℕ}
    (hm : firstRank n ≤ m) (hm' : m ≤ 2^n) :
    (fun _ : Fin n => (1:ℝ)/2) ∈ interior (convexHull ℝ (A m : Set (Point n))) ∧
    ∀ z : ℝ, 0 < z → z < 1 →
      HasSum (fun r : ℕ => (lattice (A m) r : ℝ) * z^r)
        ((realPoly (prefixNumerator A m)).eval z / (1-z)^(n+1)) := by
  obtain ⟨_,hb,hc⟩ := g.prefix m hm hm'
  have hk : cutoff n < n := by unfold cutoff; omega
  refine ⟨hc.contains_interior (by intro i; norm_num) ?_, fun _ => covered_series hb hc hk⟩
  norm_num [tent]
  exact_mod_cast hk

theorem covered_window (hn : 1000000 ≤ n) : Eulerian.Window n (1/100) ((n:ℝ)/4000) := by
  have h : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by norm_num, le_rfl, by linarith, by positivity, ?_⟩
  have h1 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 250)
    (show (250:ℝ) ≤ n/4000 by linarith) 2
  linarith only [h1,h2]

/-- Every covered binary hull of the required size satisfies all the estimates
in the finite crossing argument. -/
theorem covered_single_hull (hn : 1000000 ≤ n) (size : firstRank n ≤ B.card)
    (hb : ∀ w ∈ B, Binary w) (hc : Covered (B : Set (Point n)) (cutoff n)) :
    SingleHull (numerator B) n (1/(n:ℝ)) (1/100) ((n:ℝ)/4000) := by
  have hk : (cutoff n:ℝ) ≤ 11/50 * (n:ℝ) := by
    have hx : (cutoff n:ℝ) * 50 ≤ 11 * (n:ℝ) := by
      exact_mod_cast (show cutoff n * 50 ≤ 11*n by unfold cutoff; omega)
    linarith
  have h := covered_deficits hn hb hc hk
  have hl : 0 ≤ (numerator B).coeff 1 := by
    have h1 := (low_of_vertices B (by omega) (vertices B hb)).first
    have h2 := (firstRank_large (by omega : 512 ≤ n)).trans_le size
    have h3 : 0 < ((numerator B).coeff 1 : ℝ) := by
      rw [h1]; exact sub_pos.mpr (by exact_mod_cast h2)
    exact_mod_cast h3.le
  have hu (i : ℕ) : (realPoly (numerator B)).coeff i ≤ (Eulerian.A n).coeff i := by
    have h0 := h.nonneg i
    rwa [deficit, coeff_sub, sub_nonneg] at h0
  obtain ⟨h2,hhigh,hcoeff⟩ := shape_of_deficits hn h.degree hl hu h.grid
  obtain ⟨hs,h4⟩ := tails_of_coeff hn (numerator_constant B) h.degree hcoeff
  exact ⟨h.monic,h.degree,h2,hs,h4,hhigh,h.grid⟩

/-- The deterministic theorem. The size and coverage of the first prefix
and the insertion rule are packaged in Growth. -/
theorem covered_crossing (hn : 1000000 ≤ n) {A : ℕ → Finset (Point n)}
    (g : Growth A (cutoff n) (firstRank n) (2^n)) :
    ∃ i j, Crossings (prefixNumerator A) (firstRank n) (2^n) i j ∧
      RankLocation n (scale n) (1/(n:ℝ)) i j := by
  have he : 1/(n:ℝ) ≤ 1/20 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 20 ≤ n by omega))
  exact crossing_from_deficits (by omega) he (covered_window hn) g
    (fun _ => covered_single_hull hn)

/-- For any sequence of eventually covered chains, both threshold ranks
exist eventually and their ratios to the cube scale tend to 1 and 2. -/
theorem covered_rank_limits (A : ∀ n : ℕ, ℕ → Finset (Point n))
    (g : ∀ᶠ n in atTop, Growth (A n) (cutoff n) (firstRank n) (2^n)) :
    ∃ i j : ℕ → ℕ,
      (∀ᶠ n in atTop, Crossings (prefixNumerator (A n)) (firstRank n) (2^n) (i n) (j n)) ∧
      Tendsto (fun n => (i n:ℝ) / scale n) atTop (𝓝 1) ∧
      Tendsto (fun n => (j n:ℝ) / scale n) atTop (𝓝 2) := by
  have h (n : ℕ) : ∃ i j,
      1000000 ≤ n → Growth (A n) (cutoff n) (firstRank n) (2^n) →
        Crossings (prefixNumerator (A n)) (firstRank n) (2^n) i j ∧
        RankLocation n (scale n) (1/(n:ℝ)) i j := by
    classical
    by_cases h : 1000000 ≤ n ∧ Growth (A n) (cutoff n) (firstRank n) (2^n)
    · obtain ⟨i,j,hij⟩ := covered_crossing h.1 h.2
      exact ⟨i,j,fun _ _ => hij⟩
    exact ⟨0,0,fun hn hg => (h ⟨hn,hg⟩).elim⟩
  choose i j hij using h
  have ev := (g.and (eventually_ge_atTop 1000000)).mono (fun n hg => hij n hg.2 hg.1)
  exact ⟨i,j,ev.mono (fun _ e => e.1),
    rank_limits tendsto_one_div_atTop_nhds_zero_nat (ev.mono (fun _ e => e.2))⟩

end
end CubeCrossing
