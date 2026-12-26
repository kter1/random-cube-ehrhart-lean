import CubeCrossing.Coverage
import CubeCrossing.Incident

/-! The integer points of a binary hull are exactly the vertices used to form it. -/

namespace CubeCrossing

theorem vertices {n : ℕ} (B : Finset (Point n)) (hb : ∀ x ∈ B, Binary x) :
    points (B : Set (Point n)) 0 = B := by
  classical
  ext x
  rw [mem_points]
  constructor
  · rintro ⟨hm, hx⟩
    induction B using Finset.induction_on with
    | empty => simp at hx
    | @insert v B _ ih =>
      have hB : ∀ w ∈ B, Binary w := fun w hw => hb w (Finset.mem_insert_of_mem hw)
      rw [Finset.coe_insert] at hx
      rw [Finset.mem_insert]
      by_cases hold : x ∈ convexHull ℝ (B : Set (Point n))
      · exact Or.inr (ih hB hold)
      -- A new mesh point has no free coordinates, so incidence forces equality.
      have hi := new_incident hB (hb v (Finset.mem_insert_self _ _)) hx hold
      left
      funext i
      rcases hm i with h | h | ⟨j, _⟩
      · exact h.trans ((hi i).1 h).symm
      · exact h.trans ((hi i).2 h).symm
      · exact Fin.elim0 j
  · intro hx
    exact ⟨fun i => (hb x hx i).imp_right Or.inl, subset_convexHull ℝ _ hx⟩

end CubeCrossing
