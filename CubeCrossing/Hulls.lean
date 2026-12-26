import CubeCrossing.Meshes
import CubeCrossing.Crossing

/-! # Deterministic crossing for a chain of cube-vertex hulls

Analytic information at a single covered hull is separated from facts about
the ordering. No global root or shape assumption is imposed on the sequence.
-/

namespace CubeCrossing
open Polynomial
noncomputable section

variable {n k lo hi : ℕ} {S ε : ℝ}

/-- A prefix at which face coverage is known, followed by single fresh insertions. -/
structure Growth (A : ℕ → Finset (Point n)) (k lo hi : ℕ) : Prop where
  interval : lo ≤ hi
  size : (A lo).card = lo
  binary : ∀ v ∈ A lo, Binary v
  centers : Centers (A lo : Set (Point n)) k
  next : ∀ m, lo ≤ m → m < hi →
    ∃ v : Point n, Binary v ∧ v ∉ A m ∧ A (m+1) = insert v (A m)

/-- The hypotheses supplied by the single-hull estimates in the manuscripts.
The only required count identities are those through degree three. -/
structure HullEstimates (B : Finset (Point n)) (P : ℤ[X]) (S ε : ℝ) : Prop where
  coeffs : LowCoeffs P (B : Set (Point n)) B.card
  rank : AtRank P n S ε
  tail : TailBound P S

variable {A : ℕ → Finset (Point n)}

theorem Growth.prefix (g : Growth A k lo hi) (m : ℕ) (l : lo ≤ m) (r : m ≤ hi) :
    (A m).card = m ∧ (∀ w ∈ A m, Binary w) ∧ Covered (A m : Set (Point n)) k := by
  classical
  induction m, l using Nat.le_induction with
  | base => exact ⟨g.size, g.binary, g.centers.covered⟩
  | succ m l ih =>
    obtain ⟨size, hb, hc⟩ := ih (by omega)
    obtain ⟨v, hv, fresh, step⟩ := g.next m l r
    rw [step]
    refine ⟨by rw [Finset.card_insert_of_notMem fresh, size], ?_, hc.mono ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hv
      exact hb w hw
    · exact fun _ hw => Finset.mem_insert_of_mem hw

/-- Bounds on the actual ranks. The shift n+1 comes from the linear coefficient. -/
structure RankLocation (n : ℕ) (S ε : ℝ) (i j : ℕ) : Prop where
  first_lower : 1 - ε + ((n+1 : ℕ) : ℝ)/S < (i : ℝ)/S
  first_upper : (i : ℝ)/S ≤ 1 + ε + ((n+2 : ℕ) : ℝ)/S
  second_lower : 2 - 4*ε + ((n+1 : ℕ) : ℝ)/S < (j : ℝ)/S
  second_upper : (j : ℝ)/S ≤ 2 + 2*ε + ((n+2 : ℕ) : ℝ)/S

/-- The finite cube-hull theorem. The structural hypotheses apply independently
to each covered set. Only the initial prefix needs a center-coverage proof. -/
theorem hull_crossing (H : Finset (Point n) → ℤ[X])
    (hn : 3 ≤ n) (hS : 3 < S) (he : ε ≤ 1/20)
    (hb : Budgets n k S) (g : Growth A k lo hi)
    (estimate : ∀ B : Finset (Point n), lo ≤ B.card → (∀ w ∈ B, Binary w) →
      Covered (B : Set (Point n)) k → HullEstimates B (H B) S ε)
    (start : ((lo : ℝ) - ((n+1 : ℕ) : ℝ))/S ≤ 1/2)
    (finish : 5/2 ≤ ((hi : ℝ) - ((n+1 : ℕ) : ℝ))/S) :
    ∃ i j, Crossings (fun m => H (A m)) lo hi i j ∧ RankLocation n S ε i j := by
  classical
  have atM (m : ℕ) (l : lo ≤ m) (r : m ≤ hi) : HullEstimates (A m) (H (A m)) S ε :=
    estimate (A m) (by rw [(g.prefix m l r).1]; exact l) (g.prefix m l r).2.1 (g.prefix m l r).2.2
  have coeff (m : ℕ) (l : lo ≤ m) (r : m ≤ hi) : LowCoeffs (H (A m)) (A m : Set (Point n)) m := by
    have h := (atM m l r).coeffs
    rwa [(g.prefix m l r).1] at h
  have linear (m : ℕ) (l : lo ≤ m) (r : m ≤ hi) :
      a (H (A m)) S = (m - ((n+1 : ℕ) : ℝ))/S := by rw [a, (coeff m l r).first]
  have step (m : ℕ) (l : lo ≤ m) (r : m < hi) :
      Insertion (H (A m)) (H (A (m+1))) S := by
    obtain ⟨v, hv, _, eq⟩ := g.next m l r
    obtain ⟨_, bin, cov⟩ := g.prefix m l r.le
    have seteq : (A (m+1) : Set (Point n)) = insert v (A m : Set (Point n)) := by
      rw [eq, Finset.coe_insert]
    have q := coeff (m+1) (by omega) r
    rw [seteq] at q
    exact hull_insertion (by linarith) hb bin hv cov (coeff m l r.le) q
      (atM m l r.le).tail (atM (m+1) (by omega) r).tail
  obtain ⟨i, j, h, loc⟩ := one_crossing (P := fun m => H (A m)) hn hS he g.interval
    (fun m l r => (atM m l r).rank) step
    (by rw [linear lo le_rfl g.interval]; exact start)
    (by rw [linear hi g.interval le_rfl]; exact finish)
  have il := h.start
  have ij := h.ordered
  have jr := h.finish
  refine ⟨i, j, h, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := loc
  simp only [linear i il.le (ij.le.trans jr), linear j (il.trans ij).le jr,
    sub_div] at h1 h2 h3 h4
  have hn2 : ((n+2 : ℕ) : ℝ)/S = ((n+1 : ℕ) : ℝ)/S + 1/S := by push_cast; ring
  constructor <;> linarith only [h1, h2, h3, h4, hn2]

end
end CubeCrossing
