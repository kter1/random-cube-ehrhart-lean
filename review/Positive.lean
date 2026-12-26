import Manuscript

/-!
# Monicity and strict positivity at every observed rank

The first conjunct supplies a numerator at every observed rank. The second
requires the extra properties for every numerator satisfying the same
integer lattice-count identity. Both assertions concern one ordering.
-/

namespace Referee
noncomputable section
open Polynomial Filter Topology CubeCrossing CubeCrossing.RandomHull

variable {n : ℕ}

def PositiveEvent (σ : Drawing n) : Prop :=
  PaperEvent σ ∧
  ∀ m : ℕ, start n ≤ m → m ≤ 2^n →
    ∀ H : ℤ[X], Counts (hull σ m) H →
      H.Monic ∧ ∀ i : ℕ, i < n → 0 < H.coeff i

theorem positive_of_initial (hn : 1000000 ≤ n) {σ : Orderings n}
    (h : Initial σ) : PositiveEvent σ := by
  have hs := success_of_initial hn h
  refine ⟨translation (by omega) hs, ?_⟩
  intro m hl hr H hc
  rw [start_eq] at hl
  have g := prefix_growth (σ := σ) (firstRank_valid (n := n) (by omega)) h
  obtain ⟨size,hb,hcov⟩ := g.prefix m hl hr
  have e := hs.prefixes m hl hr
  let B := prefixSet σ m
  have hh : (convexHull ℝ (B : Set (Point n))).Nonempty :=
    ⟨_, interior_subset e.interior_point⟩
  have agree := lattice_agrees (B := B) (prefix_binary σ) hh
  have counted : Counts (hull σ m) (numerator B) := by
    rw [hull_eq]
    refine ⟨fun r => (agree r).1, ?_⟩
    intro d
    rw [series_coeff (P := numerator B) (n := n) (L := lattice B) e.series d]
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun x : ℤ =>
      (-1:ℤ)^j * (n+1).choose j * x) (agree (d-j)).2)
  rw [unique_numerator hc counted]
  exact ⟨(covered_single_hull hn (by rwa [size]) hb hcov).monic, positive hn h hl hr⟩

theorem positive_finite_bound (hn : 1000000 ≤ n) :
    1 - Real.exp (-((n:ℝ)^3/4)) ≤
      chance (Ω := Orderings n) (@PositiveEvent n) :=
  (initial_coverage (n := n) (by omega)).trans
    (chance_mono (E := @Initial n) (fun _ h => positive_of_initial hn h))

theorem positive_one_crossing :
    Tendsto (fun n => chance (Ω := Orderings n) (@PositiveEvent n)) atTop (𝓝 1) :=
  high_probability (E := @PositiveEvent)
    ((eventually_ge_atTop (1000000 : ℕ)).mono fun _ hn => positive_finite_bound hn)

/-- The fraction of all vertex orderings with the strengthened conclusion. -/
def positiveFraction (n : ℕ) : ℝ :=
  (Nat.card {σ : Drawing n // PositiveEvent σ} : ℝ) / Nat.factorial (2^n)

theorem positiveFraction_eq (n : ℕ) :
    positiveFraction n = chance (Ω := Orderings n) (@PositiveEvent n) := by
  change positiveFraction n =
    (Nat.card {σ : Drawing n // PositiveEvent σ} : ℝ) / Fintype.card (Orderings n)
  rw [positiveFraction, size_of_space]

theorem positive_fraction_bound (hn : 1000000 ≤ n) :
    1 - Real.exp (-((n:ℝ)^3/4)) ≤ positiveFraction n := by
  rw [positiveFraction_eq]
  exact positive_finite_bound hn

theorem positive_fraction_limit : Tendsto positiveFraction atTop (𝓝 1) := by
  rw [funext positiveFraction_eq]
  exact positive_one_crossing

end
end Referee
