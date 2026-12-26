import CubeCrossing.Endpoints
import CubeCrossing.HullGrid

/-! # The deterministic crossing theorem with numerical and grid inputs discharged -/

namespace CubeCrossing
open Polynomial
noncomputable section

variable {n : ℕ} {ε γ R : ℝ} {A : ℕ → Finset (Point n)}

/-- At most two choices in each coordinate. -/
theorem binary_card (B : Finset (Point n)) (hb : ∀ w ∈ B, Binary w) : B.card ≤ 2^n := by
  classical
  let code : ↥B → (Fin n → Bool) := fun v i => decide (v.val i = 1)
  have hi : Function.Injective code := by
    intro v w heq
    apply Subtype.ext
    funext i
    have h := congrFun heq i
    rcases hb v v.property i with hv | hv <;>
      rcases hb w w.property i with hw | hw <;> simp [code, hv, hw] at h ⊢
  simpa using Fintype.card_le_of_injective code hi

theorem linear_deficit (hn : 3 ≤ n) (B : Finset (Point n)) (hb : ∀ w ∈ B, Binary w) :
    |(realPoly (numerator B)).coeff 1 - (Eulerian.A n).coeff 1| ≤ (2:ℝ)^n := by
  have hc := (low_of_vertices B hn (vertices B hb)).first
  have hl : (B.card:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast binary_card B hb
  rw [realPoly, coeff_map, Eulerian.A_linear]
  change |((numerator B).coeff 1 : ℝ) - _| ≤ _
  rw [hc, abs_le]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) B.card, show 0 ≤ (2:ℝ)^n by positivity]

/-- The remaining single-hull estimates. No zeros or sign brackets are assumed. -/
structure SingleHull (P : ℤ[X]) (n : ℕ) (ε γ R : ℝ) : Prop where
  monic : P.Monic
  degree : P.natDegree = n - 1
  quadratic : |b P (scale n) - 1| ≤ ε
  small : ∀ u : ℝ, 0 < u → u ≤ 3 → |tail P (scale n) u| ≤ ε
  fourth : TailBound P (scale n)
  higher : ∀ i : ℕ, 2 ≤ i → i < P.natDegree → P.coeff (i-1) * P.coeff (i+1) < P.coeff i ^ 2
  deficits : Eulerian.Deficits (realPoly P) n γ R

theorem SingleHull.structural (hn : 512 ≤ n) (hw : Eulerian.Window n γ R)
    {B : Finset (Point n)} (hb : ∀ w ∈ B, Binary w) (h : SingleHull (numerator B) n ε γ R) :
    Structural (numerator B) n (scale n) ε := by
  refine ⟨h.monic, h.degree, h.quadratic, h.small, h.fourth, h.higher,
    -Eulerian.z n 3, ?_, ?_⟩
  · rw [neg_div]
    exact neg_lt_neg (third_large hn)
  · exact Eulerian.hull_grid hn (by rw [realPoly_degree, h.degree]) hw
      (linear_deficit (by omega) B hb) h.deficits

/-- The original structural theorem without the two budgets, the scale
inequality or either endpoint estimate as hypotheses. -/
theorem crossing_from_structural
    (hn : 4096 ≤ n) (he : ε ≤ 1/20)
    (g : Growth A (cutoff n) (firstRank n) (2^n))
    (estimate : ∀ B : Finset (Point n), firstRank n ≤ B.card → (∀ w ∈ B, Binary w) →
      Covered (B : Set (Point n)) (cutoff n) → Structural (numerator B) n (scale n) ε) :
    ∃ i j, Crossings (prefixNumerator A) (firstRank n) (2^n) i j ∧
      RankLocation n (scale n) ε i j := by
  have hn' : 512 ≤ n := by omega
  exact deterministic_one_crossing (by omega) (scale_large hn') he (budgets_of_ge hn') g
    (firstRank_large hn') estimate (start_large hn) (finish_large hn')

/-- Explicit numerical specialization. Only growth, coefficient estimates and
the central error on a single covered hull remain as geometric inputs. -/
theorem crossing_from_deficits
    (hn : 4096 ≤ n) (he : ε ≤ 1/20) (hw : Eulerian.Window n γ R)
    (g : Growth A (cutoff n) (firstRank n) (2^n))
    (estimate : ∀ B : Finset (Point n), firstRank n ≤ B.card → (∀ w ∈ B, Binary w) →
      Covered (B : Set (Point n)) (cutoff n) → SingleHull (numerator B) n ε γ R) :
    ∃ i j, Crossings (prefixNumerator A) (firstRank n) (2^n) i j ∧
      RankLocation n (scale n) ε i j := by
  exact crossing_from_structural hn he g (fun B size bin cov =>
    (estimate B size bin cov).structural (by omega) hw bin)

end
end CubeCrossing
