import CubeCrossing.Cube
import Mathlib.Analysis.Convex.Join

/-! A new point in the convex hull lies on cube faces incident to the inserted vertex. -/

namespace CubeCrossing

/-- Every coordinate of a new point fixed at an endpoint agrees with the inserted vertex. -/
theorem new_incident {n : ℕ} {A : Set (Point n)} {v x : Point n}
    (hA : ∀ w ∈ A, Binary w) (hv : Binary v)
    (hx : x ∈ convexHull ℝ (insert v A)) (hnew : x ∉ convexHull ℝ A) :
    Incident v x := by
  rcases Set.eq_empty_or_nonempty A with rfl | hne
  · rw [insert_empty_eq, convexHull_singleton, Set.mem_singleton_iff] at hx
    subst x
    exact fun _ => ⟨id, id⟩
  have hcube : A ⊆ Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    rcases hA w hw i with h | h <;> simp [h]
  rw [convexHull_insert hne, convexJoin_singleton_left] at hx
  obtain ⟨y, hy, a, b, ha, hb, hab, rfl⟩ := Set.mem_iUnion₂.mp hx
  have hycube (i : Fin n) : y i ∈ Set.Icc (0 : ℝ) 1 :=
    convexHull_min hcube (convex_pi fun _ _ => convex_Icc _ _) hy i (Set.mem_univ i)
  -- The coefficient of the new vertex must be strictly positive.
  rcases ha.eq_or_lt with ha | ha
  · subst a
    rw [zero_add] at hab
    subst b
    exact (hnew (by simpa using hy)).elim
  intro i
  change (a * v i + b * y i = 0 → v i = 0) ∧ (a * v i + b * y i = 1 → v i = 1)
  rcases hv i with hi | hi
  · refine ⟨fun _ => hi, fun he => ?_⟩
    have hby : b * y i ≤ b := mul_le_of_le_one_right hb (hycube i).2
    rw [hi, mul_zero, zero_add] at he
    exact ((hby.trans_lt (lt_add_of_pos_left b ha)).ne (he.trans hab.symm)).elim
  · refine ⟨fun he => ?_, fun _ => hi⟩
    have hby : 0 ≤ b * y i := mul_nonneg hb (hycube i).1
    rw [hi, mul_one] at he
    exact (add_pos_of_pos_of_nonneg ha hby).ne' he |>.elim

end CubeCrossing
