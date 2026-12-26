import CubeCrossing.Numerator
import CubeCrossing.Vertices
import Mathlib.Analysis.Real.Sqrt

/-! # One crossing for the Ehrhart numerator, conditional on single-hull bounds -/

namespace CubeCrossing
open Polynomial
noncomputable section

variable {n k lo hi : ℕ} {S ε : ℝ} {A : ℕ → Finset (Point n)}

/-- Remaining structural inputs for one covered hull. Neither first-index
log-concavity nor the type of the final two roots is an input. -/
structure Structural (P : ℤ[X]) (n : ℕ) (S ε : ℝ) : Prop where
  monic : P.Monic
  degree : P.natDegree = n - 1
  quadratic : |b P S - 1| ≤ ε
  small : ∀ u : ℝ, 0 < u → u ≤ 3 → |tail P S u| ≤ ε
  fourth : TailBound P S
  higher : ∀ i : ℕ, 2 ≤ i → i < P.natDegree → P.coeff (i-1) * P.coeff (i+1) < P.coeff i ^ 2
  brackets : ∃ c : ℝ, c < -3 / S ∧ 0 < (realPoly P).eval c ∧ Grid (realPoly P) (n-3) c

def prefixNumerator (A : ℕ → Finset (Point n)) (m : ℕ) : ℤ[X] := numerator (A m)

theorem numerator_crossing (hn : 3 ≤ n) (hS : 3 < S) (he : ε ≤ 1/20)
    (hb : Budgets n k S) (g : Growth A k lo hi) (hl : n+1 < lo)
    (estimate : ∀ B : Finset (Point n), lo ≤ B.card → (∀ w ∈ B, Binary w) →
      Covered (B : Set (Point n)) k → Structural (numerator B) n S ε)
    (start : ((lo : ℝ) - ((n+1 : ℕ) : ℝ))/S ≤ 1/2)
    (finish : 5/2 ≤ ((hi : ℝ) - ((n+1 : ℕ) : ℝ))/S) :
    ∃ i j, Crossings (prefixNumerator A) lo hi i j ∧ RankLocation n S ε i j := by
  refine hull_crossing numerator hn hS he hb g ?_ start finish
  intro B size bin cov
  have h := estimate B size bin cov
  have lc := low_of_vertices B hn (vertices B bin)
  refine ⟨lc, ⟨h.monic, h.degree, numerator_constant B, ?_, h.quadratic, h.small,
    h.higher, h.brackets⟩, h.fourth⟩
  rw [a, lc.first]
  exact div_pos (sub_pos.mpr (by exact_mod_cast hl.trans_le size)) (by linarith)

def scale (n : ℕ) : ℝ := (Real.sqrt 3) ^ n
def cutoff (n : ℕ) : ℕ := 11*n / 50
def firstRank (n : ℕ) : ℕ := n^3 * 2^(n - cutoff n)

/-- The supplement's deterministic conclusion, specialized to its cutoff and
sample scale. All assumptions about sufficiently large n are explicit. -/
theorem deterministic_one_crossing
    (hn : 3 ≤ n) (hS : 3 < scale n) (he : ε ≤ 1/20)
    (hb : Budgets n (cutoff n) (scale n))
    (g : Growth A (cutoff n) (firstRank n) (2^n))
    (hl : n+1 < firstRank n)
    (estimate : ∀ B : Finset (Point n), firstRank n ≤ B.card → (∀ w ∈ B, Binary w) →
      Covered (B : Set (Point n)) (cutoff n) → Structural (numerator B) n (scale n) ε)
    (start : ((firstRank n : ℝ) - ((n+1 : ℕ) : ℝ))/scale n ≤ 1/2)
    (finish : 5/2 ≤ (((2^n : ℕ) : ℝ) - ((n+1 : ℕ) : ℝ))/scale n) :
    ∃ i j, Crossings (prefixNumerator A) (firstRank n) (2^n) i j ∧
      RankLocation n (scale n) ε i j :=
  numerator_crossing hn hS he hb g hl estimate start finish

end
end CubeCrossing
