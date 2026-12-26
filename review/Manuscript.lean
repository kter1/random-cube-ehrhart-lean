import Lattice
import SampleCheck
import RootCheck
import SeriesCheck

/-! Proposed Theorem 1, stated separately from the package's event.
The polynomial is fixed by the counting series in every degree. -/

namespace Referee
noncomputable section
open Polynomial Filter Topology

variable {n : ℕ}

/-- The coefficient identity in the manuscript, with no degree cutoff. -/
def Counts (P : Set (Fin n → ℝ)) (H : ℤ[X]) : Prop :=
  (∀ r, (IntegerPoints P r).Finite) ∧
  ∀ i, H.coeff i = ∑ j ∈ Finset.range (i+1),
    (-1:ℤ)^j * (n+1).choose j * ((IntegerPoints P (i-j)).ncard : ℤ)

theorem unique_numerator {P : Set (Fin n → ℝ)} {H G : ℤ[X]}
    (h : Counts P H) (g : Counts P G) : H = G := by
  ext i
  exact (h.2 i).trans (g.2 i).symm

/-- The lower-dimensional convention is resolved by proving nonempty
ambient interior at every observed rank. No restriction is imposed earlier. -/
def PaperEvent (σ : Drawing n) : Prop :=
  ∃ K₁ K₂ : ℕ, start n < K₁ ∧ K₁ < K₂ ∧ K₂ ≤ 2^n ∧
  ∀ m : ℕ, start n ≤ m → m ≤ 2^n →
    (interior (hull σ m)).Nonempty ∧
    ∃ H : ℤ[X], Counts (hull σ m) H ∧ H.natDegree = n-1 ∧
      ((∀ i : ℕ, 1 ≤ i → i < n-1 → H.coeff (i-1) * H.coeff (i+1) < H.coeff i ^ 2)
        ↔ K₁ ≤ m) ∧
      (AllNegative n (H.map (Int.castRingHom ℝ)) ↔ K₂ ≤ m) ∧
      (m < K₂ → Pair n (H.map (Int.castRingHom ℝ)))

/-- Literal proportion of all (2^n)! permutations satisfying the manuscript. -/
def fraction (n : ℕ) : ℝ :=
  (Nat.card {σ : Drawing n // PaperEvent σ} : ℝ) / Nat.factorial (2^n)

open CubeCrossing CubeCrossing.RandomHull

theorem translation (hn : 3 ≤ n) {σ : Orderings n} (h : Success σ) : PaperEvent σ := by
  obtain ⟨⟨i,j⟩,⟨c,_⟩,_⟩ := h.ranks
  unfold PaperEvent
  rw [start_eq]
  refine ⟨i,j,c.start,c.ordered,c.finish,?_⟩
  intro m hl hr
  have e := h.prefixes m hl hr
  let B := prefixSet σ m
  let H := prefixNumerator (prefixSet σ) m
  have dh : H.natDegree = n-1 := (realPoly_degree H).symm.trans e.degree
  have hh : (convexHull ℝ (B : Set (Point n))).Nonempty :=
    ⟨_, interior_subset e.interior_point⟩
  have agree := lattice_agrees (B := B) (prefix_binary σ) hh
  rw [hull_eq]
  refine ⟨⟨_,e.interior_point⟩,H,⟨fun r => (agree r).1,?_⟩,dh,?_,?_,?_⟩
  · intro d
    rw [series_coeff (P := H) (n := n) (L := lattice B) e.series d]
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun x : ℤ =>
      (-1:ℤ)^j * (n+1).choose j * x) (agree (d-j)).2)
  · have hLC : StrictLC H ↔ i ≤ m := c.lc m hl hr
    rwa [StrictLC,dh] at hLC
  · exact (all_iff hn e.degree).symm.trans (c.real m hl hr)
  · exact fun hm => pair_count hn e.degree (c.pair m hl hm)

theorem fraction_eq (n : ℕ) : fraction n = chance (Ω := Orderings n) (@PaperEvent n) := by
  change fraction n = (Nat.card {σ : Drawing n // PaperEvent σ} : ℝ) / Fintype.card (Orderings n)
  rw [fraction, size_of_space]

theorem finite_bound (hn : 1000000 ≤ n) :
    1 - Real.exp (-((n:ℝ)^3/4)) ≤ fraction n := by
  rw [fraction_eq]
  exact (one_crossing_probability hn).trans
    (chance_mono (Ω := Orderings n) (E := @Success n) (F := @PaperEvent n)
      fun _ h => translation (n := n) (by omega) h)

/-- The released limit, applied to the literal event above. -/
theorem manuscript_one_crossing : Tendsto fraction atTop (𝓝 1) := by
  apply probabilistic_one_crossing.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    rw [fraction_eq]
    exact chance_mono (Ω := Orderings n) (E := @Success n) (F := @PaperEvent n)
      fun _ h => translation hn h
  · exact Eventually.of_forall fun n => by
      rw [fraction_eq]
      exact chance_le_one (Ω := Orderings n) (@PaperEvent n)

end
end Referee
