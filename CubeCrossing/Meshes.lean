import CubeCrossing.Coverage
import CubeCrossing.Incident
import CubeCrossing.Counting
import CubeCrossing.Thirds
import CubeCrossing.Increment

/-! # Translating point counts into insertion estimates -/

namespace CubeCrossing
noncomputable section
open Polynomial

variable {n k : ℕ} {A : Set (Point n)} {v : Point n} {P Q : ℤ[X]} {S : ℝ}

def count (A : Set (Point n)) (r : ℕ) : ℝ := (points A r).card

/-- Count only newly covered points. Each one uses the inserted vertex. -/
theorem mesh_change (r j : ℕ) (hA : ∀ w ∈ A, Binary w) (hv : Binary v)
    (full : ∀ x, OnMesh r x → j ≤ (free x).card → x ∈ convexHull ℝ A) :
    |count (insert v A) r - count A r| ≤ (budget n r j : ℝ) := by
  classical
  have sub := points_mono (Set.subset_insert v A) r
  let t := points (insert v A) r \ points A r
  have ht : t.card ≤ budget n r j := by
    apply count_incident (v := v)
    intro x hx
    obtain ⟨hn, ho⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hm, hh⟩ := mem_points.mp hn
    have hnew : x ∉ convexHull ℝ A := fun ha => ho (mem_points.mpr ⟨hm, ha⟩)
    exact ⟨hm, new_incident hA hv hh hnew, lt_of_not_ge (fun hj => hnew (full x hm hj))⟩
  have heq : count (insert v A) r - count A r = t.card := by
    rw [count, count, show t.card = _ from Finset.card_sdiff_of_subset sub,
      Nat.cast_sub (Finset.card_le_card sub)]
  rw [heq, abs_of_nonneg (by positivity : 0 ≤ (t.card : ℝ))]
  exact_mod_cast ht

theorem halves_change (hA : ∀ w ∈ A, Binary w) (hv : Binary v) (hc : Covered A k) :
    |count (insert v A) 1 - count A 1| ≤ (budget n 1 k : ℝ) :=
  mesh_change 1 k hA hv hc

theorem thirds_change (hA : ∀ w ∈ A, Binary w) (hv : Binary v) (hc : Covered A k) :
    |count (insert v A) 2 - count A 2| ≤ (budget n 2 ((3*k+1)/2) : ℝ) :=
  mesh_change 2 _ hA hv (fun x hx hj => hc.thirds x hx (by omega))

/-- Low coefficients in terms of m and the mesh counts for dilations two and three.
These identities are the input from the Ehrhart generating series. -/
structure LowCoeffs (P : ℤ[X]) (A : Set (Point n)) (m : ℕ) : Prop where
  first : (P.coeff 1 : ℝ) = m - ((n+1 : ℕ) : ℝ)
  second : (P.coeff 2 : ℝ) = count A 1 - ((n+1 : ℕ) : ℝ) * m + (n+1).choose 2
  third : (P.coeff 3 : ℝ) = count A 2 - ((n+1 : ℕ) : ℝ) * count A 1 +
    ((n+1).choose 2 : ℝ) * m - (n+1).choose 3

/-- Two explicit numerical conditions sufficient for the insertion bounds. -/
structure Budgets (n k : ℕ) (S : ℝ) : Prop where
  halves : (budget n 1 k : ℝ) + ((n+1 : ℕ) : ℝ) ≤ S / 10
  thirds : (budget n 2 ((3*k+1)/2) : ℝ) + ((n+1 : ℕ) : ℝ) * budget n 1 k +
    (n+1).choose 2 ≤ S^2 / 36

def TailBound (P : ℤ[X]) (S : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 3 → |fourthTail P S u| ≤ (1/S)/8

theorem hull_insertion {m : ℕ}
    (hs : 0 < S) (hb : Budgets n k S) (hA : ∀ w ∈ A, Binary w) (hv : Binary v)
    (hc : Covered A k) (p : LowCoeffs P A m) (q : LowCoeffs Q (insert v A) (m+1))
    (tp : TailBound P S) (tq : TailBound Q S) : Insertion P Q S := by
  refine InsertionData.toInsertion (N := n+1) (B2 := budget n 1 k)
    (B3 := budget n 2 ((3*k+1)/2)) ⟨?_, ?_, hb.halves, hb.thirds, tp, tq⟩ hs
  · rw [p.first, q.first, Nat.cast_add m 1, Nat.cast_one]
    ring
  · refine ⟨_, _, halves_change hA hv hc, thirds_change hA hv hc, ?_, ?_⟩
    · rw [p.second, q.second, Nat.cast_add m 1, Nat.cast_one]
      ring
    · rw [p.third, q.third, Nat.cast_add m 1, Nat.cast_one]
      ring

end
end CubeCrossing
