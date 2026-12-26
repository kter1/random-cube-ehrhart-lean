import CubeCrossing

namespace Referee
open CubeCrossing
noncomputable section

/-- Integer vectors in the dilation of a set in the ambient real vector space. -/
def IntegerPoints {n : ℕ} (P : Set (Point n)) (r : ℕ) : Set (Fin n → ℤ) :=
  {y | ∃ x ∈ P, ∀ i, (y i : ℝ) = (r:ℝ) * x i}

private theorem mesh_iff_integral {r : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (t = 0 ∨ t = 1 ∨ ∃ j : Fin r, t = ((j.val:ℝ) + 1) / ((r:ℝ) + 1)) ↔
      ∃ y : ℤ, (y:ℝ) = ((r:ℝ) + 1) * t := by
  have hd : 0 < (r:ℝ) + 1 := by positivity
  constructor
  · rintro (rfl | rfl | ⟨j,rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨(r:ℤ) + 1, by simp⟩
    · exact ⟨(j.val:ℤ) + 1, by rw [mul_div_cancel₀ _ hd.ne']; push_cast; rfl⟩
  · rintro ⟨y, hy⟩
    have hlo : 0 ≤ y := by
      have : (0:ℝ) ≤ y := hy.symm ▸ mul_nonneg hd.le ht.1
      exact_mod_cast this
    have hhi : y ≤ (r:ℤ) + 1 := by
      have : (y:ℝ) ≤ (r:ℝ) + 1 := hy.symm ▸ mul_le_of_le_one_right hd.le ht.2
      exact_mod_cast this
    have he : t = (y:ℝ) / ((r:ℝ) + 1) :=
      (eq_div_iff hd.ne').mpr ((mul_comm _ _).trans hy.symm)
    by_cases h0 : y = 0
    · left; simpa [h0] using he
    by_cases h1 : y = (r:ℤ) + 1
    · right; left; simpa [h1, hd.ne'] using he
    right; right
    refine ⟨⟨(y-1).toNat, by omega⟩, ?_⟩
    have hval : (((y-1).toNat:ℝ) + 1) = y := by
      exact_mod_cast (show ((y-1).toNat:ℤ) + 1 = y by omega)
    exact he.trans (congrArg (fun z => z / ((r:ℝ) + 1)) hval.symm)

/-- Division by the positive dilation factor maps integer vectors bijectively
onto the counted mesh points, with both endpoints included in each coordinate. -/
private theorem mesh_bijection {n : ℕ} {B : Finset (Point n)}
    (hb : ∀ v ∈ B, Binary v) (r : ℕ) :
    Set.BijOn (fun y : Fin n → ℤ => fun i => (y i : ℝ) / ((r:ℝ) + 1))
      (IntegerPoints (convexHull ℝ (B : Set (Point n))) (r+1))
      (points (B : Set (Point n)) r : Set (Point n)) := by
  have hd : (r:ℝ) + 1 ≠ 0 := by positivity
  have hcube : (B : Set (Point n)) ⊆ Set.univ.pi (fun _ : Fin n => Set.Icc (0:ℝ) 1) := by
    intro v hv i _
    rcases hb v hv i with h | h <;> simp [h]
  have bounds {x : Point n} (hx : x ∈ convexHull ℝ (B : Set (Point n))) (i : Fin n) :
      x i ∈ Set.Icc (0:ℝ) 1 :=
    convexHull_min hcube (convex_pi fun _ _ => convex_Icc _ _) hx i (Set.mem_univ i)
  refine ⟨?_, ?_, ?_⟩
  · rintro y ⟨x, hx, hy⟩
    simp only [Nat.cast_add_one] at hy
    have he : (fun i => (y i : ℝ) / ((r:ℝ) + 1)) = x := by
      funext i
      rw [hy i, mul_div_cancel_left₀ _ hd]
    change (fun i => (y i : ℝ) / ((r:ℝ) + 1)) ∈ points (B : Set (Point n)) r
    rw [he]
    exact mem_points.mpr ⟨fun i => (mesh_iff_integral (bounds hx i)).mpr ⟨y i, hy i⟩, hx⟩
  · intro y _ z _ he
    funext i
    exact Int.cast_injective (α := ℝ) ((div_left_inj' hd).mp (congrFun he i))
  · intro x hx
    obtain ⟨hm, hx'⟩ := mem_points.mp hx
    choose y hy using fun i => (mesh_iff_integral (bounds hx' i)).mp (hm i)
    refine ⟨y, ⟨x, hx', by simpa only [Nat.cast_add_one] using hy⟩, ?_⟩
    funext i
    change (y i : ℝ) / ((r:ℝ) + 1) = x i
    rw [hy i, mul_div_cancel_left₀ _ hd]

theorem lattice_agrees {n : ℕ} {B : Finset (Point n)} (hb : ∀ v ∈ B, Binary v)
    (hne : (convexHull ℝ (B : Set (Point n))).Nonempty) (r : ℕ) :
    (IntegerPoints (convexHull ℝ (B : Set (Point n))) r).Finite ∧
    lattice B r = ((IntegerPoints (convexHull ℝ (B : Set (Point n))) r).ncard : ℤ) := by
  cases r with
  | zero =>
    have he : IntegerPoints (convexHull ℝ (B : Set (Point n))) 0 = {0} := by
      ext y
      constructor
      · rintro ⟨x, _, hy⟩
        apply Set.mem_singleton_iff.mpr
        funext i
        simpa using hy i
      · rintro (rfl : y = 0)
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, hx, by simp⟩
    rw [he]
    exact ⟨Set.finite_singleton _, by simp [lattice]⟩
  | succ r =>
    have h := mesh_bijection hb r
    refine ⟨h.finite_iff_finite.mpr (Finset.finite_toSet _), ?_⟩
    rw [h.ncard_eq, Set.ncard_coe_finset, lattice]

end
end Referee
