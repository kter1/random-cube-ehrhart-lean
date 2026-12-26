import CubeCrossing.Cube
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Higher face centers and points in a scaled hull -/

namespace CubeCrossing
noncomputable section
variable {n k : ℕ} {A B : Set (Point n)}

/-- Coverage at exactly the chosen face dimension. -/
def Centers (A : Set (Point n)) (k : ℕ) : Prop :=
  ∀ x, OnMesh 1 x → (free x).card = k → x ∈ convexHull ℝ A

theorem Covered.mono (h : Covered A k) (hAB : A ⊆ B) : Covered B k :=
  fun x hx hk => convexHull_mono hAB (h x hx hk)

/-- Freeze one free coordinate at both endpoints and average. -/
theorem Centers.covered (h : Centers A k) : Covered A k := by
  intro x hx hk
  generalize hd : (free x).card = d at *
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases eq : d = k
    · exact h x hx (hd.trans eq)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (free x).card by omega)
    have hhalf : x i = 1/2 := by
      have hm := (Finset.mem_filter.mp hi).2
      rcases hx i with h0 | h1 | ⟨j, hj⟩
      · exact (hm.1 h0).elim
      · exact (hm.2 h1).elim
      have : j.val = 0 := by omega
      norm_num [hj, this]
    let y (t : ℝ) : Point n := fun j => if j = i then t else x j
    have freeze (t : ℝ) (ht : t = 0 ∨ t = 1) : y t ∈ convexHull ℝ A := by
      have hy : OnMesh 1 (y t) := by
        intro j
        by_cases he : j = i
        · subst j
          simp only [y, if_true]
          exact ht.imp_right Or.inl
        simpa only [y, if_neg he] using hx j
      have hf : free (y t) = (free x).erase i := by
        ext j
        by_cases he : j = i
        · subst j
          rcases ht with rfl | rfl <;> simp [free, y]
        simp [free, y, he]
      have hc : (free (y t)).card = d - 1 := by
        rw [hf, Finset.card_erase_of_mem hi, hd]
      exact ih (d-1) (by omega) (y t) hy hc (by omega)
    have hx' : (1/2 : ℝ) • y 0 + (1/2 : ℝ) • y 1 = x := by
      funext j
      by_cases hj : j = i
      · subst j
        norm_num [y, hhalf]
      simp [y, hj]
      ring
    rw [← hx']
    exact convex_convexHull ℝ A (freeze 0 (.inl rfl)) (freeze 1 (.inr rfl))
      (by norm_num) (by norm_num) (by norm_num)

private theorem mesh_finite (n r : ℕ) : {x : Point n | OnMesh r x}.Finite := by
  let v : Fin r → ℝ := fun j => ((j.val : ℝ) + 1) / ((r : ℝ) + 1)
  let t : Set ℝ := insert 0 (insert 1 (Set.range v))
  have ht : t.Finite := ((Set.finite_range v).insert 1).insert 0
  refine (Set.Finite.pi' (t := fun _ : Fin n => t) (fun _ => ht)).subset ?_
  intro x hx i
  rcases hx i with h0 | h1 | ⟨j, hj⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr ⟨j, hj.symm⟩)

/-- All mesh points in the hull, in the original unit-cube coordinates. -/
def points (A : Set (Point n)) (r : ℕ) : Finset (Point n) :=
  ((mesh_finite n r).inter_of_left (convexHull ℝ A)).toFinset

@[simp] theorem mem_points {x : Point n} {r : ℕ} :
    x ∈ points A r ↔ OnMesh r x ∧ x ∈ convexHull ℝ A := by
  simp [points]

theorem points_mono (h : A ⊆ B) (r : ℕ) : points A r ⊆ points B r := by
  intro x hx
  exact mem_points.mpr ⟨(mem_points.mp hx).1, convexHull_mono h (mem_points.mp hx).2⟩

end
end CubeCrossing
