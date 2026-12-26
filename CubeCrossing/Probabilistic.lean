import CubeCrossing.CoveredCrossing
import CubeCrossing.RandomCoverage

/-! # One crossing for each property along a uniform random ordering

All statements concern the same ordering at all observed ranks. The event
whose probability tends to one carries no coverage hypothesis.
-/

namespace CubeCrossing.RandomHull
noncomputable section
open Filter Topology Real

variable {n : ℕ}

/-- An observed prefix is full dimensional and its degree n−1 polynomial
represents the Ehrhart series at every real argument in (0,1). -/
structure EhrhartPrefix (σ : Orderings n) (m : ℕ) : Prop where
  interior_point : (fun _ : Fin n => (1:ℝ)/2) ∈
    interior (convexHull ℝ (prefixSet σ m : Set (Point n)))
  degree : (realPoly (prefixNumerator (prefixSet σ) m)).natDegree = n-1
  series : ∀ z : ℝ, 0 < z → z < 1 →
    HasSum (fun r : ℕ => (lattice (prefixSet σ m) r : ℝ) * z^r)
      ((realPoly (prefixNumerator (prefixSet σ) m)).eval z / (1-z)^(n+1))

/-- Both permanent crossings, the full root dichotomy and finite rank bounds.
The quantifier over ranks is inside the event on a single ordering. -/
structure Success (σ : Orderings n) : Prop where
  prefixes : ∀ m, firstRank n ≤ m → m ≤ 2^n → EhrhartPrefix σ m
  ranks : ∃! ij : ℕ × ℕ,
    Crossings (prefixNumerator (prefixSet σ)) (firstRank n) (2^n) ij.1 ij.2 ∧
    RankLocation n (scale n) (1/(n:ℝ)) ij.1 ij.2

theorem success_of_initial (hn : 1000000 ≤ n) {σ : Orderings n} (h : Initial σ) :
    Success σ := by
  have g := prefix_growth (σ := σ) (firstRank_valid (n := n) (by omega)) h
  constructor
  · intro m hm hr
    obtain ⟨size,hb,hc⟩ := g.prefix m hm hr
    obtain ⟨hi,hs⟩ := g.prefix_series (by omega) hm hr
    refine ⟨hi,?_,hs⟩
    rw [realPoly_degree]
    exact (covered_single_hull hn (by rwa [size]) hb hc).degree
  · obtain ⟨i,j,hij,loc⟩ := covered_crossing hn g
    refine ⟨(i,j),⟨hij,loc⟩,?_⟩
    rintro ⟨i',j'⟩ ⟨h',_⟩
    exact Prod.ext (h'.unique hij).1 (h'.unique hij).2

/-- A finite lower bound, uniform over the entire observed interval. -/
theorem one_crossing_probability (hn : 1000000 ≤ n) :
    1 - exp (-((n:ℝ)^3/4)) ≤ chance (@Success n) :=
  (initial_coverage (n := n) (by omega)).trans
    (chance_mono fun _ h => success_of_initial hn h)

/-- Proposed Theorem 1 of the fixed-size supplement. -/
theorem probabilistic_one_crossing :
    Tendsto (fun n => chance (@Success n)) atTop (𝓝 1) :=
  high_probability (E := @Success)
    ((eventually_ge_atTop (1000000 : ℕ)).mono fun n hn => one_crossing_probability (n := n) hn)

/-- Positive probability in each stated dimension also gives a deterministic example. -/
theorem exists_success (hn : 1000000 ≤ n) : ∃ σ : Orderings n, Success σ := by
  by_contra! h
  have hp := one_crossing_probability hn
  rw [chance_empty h, sub_nonpos, one_le_exp_iff] at hp
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact (neg_lt_zero.mpr (by positivity : 0 < (n:ℝ)^3/4)).not_ge hp

/-- A joint statement that avoids assigning artificial ranks to failed orderings. -/
def Near (δ : ℝ) (σ : Orderings n) : Prop :=
  Success σ ∧ ∃ i j : ℕ, Crossings (prefixNumerator (prefixSet σ)) (firstRank n) (2^n) i j ∧
    |(i:ℝ) / scale n - 1| < δ ∧ |(j:ℝ) / scale n - 2| < δ

theorem rank_concentration {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => chance (@Near n δ)) atTop (𝓝 1) := by
  apply high_probability (E := fun n => @Near n δ)
  filter_upwards [eventually_ge_atTop (1000000 : ℕ), location_close hδ] with n hn hc
  apply (one_crossing_probability hn).trans
  apply chance_mono
  intro σ hs
  obtain ⟨⟨i,j⟩,⟨hij,loc⟩,_⟩ := hs.ranks
  exact ⟨hs,i,j,hij,hc i j loc⟩

end
end CubeCrossing.RandomHull
