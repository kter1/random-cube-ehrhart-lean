import CubeCrossing.Cube
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Covering the thirds mesh by averages of three face centers -/

namespace CubeCrossing
noncomputable section

variable {n : ℕ}

/-- Round the free coordinates in `s` to the nearer endpoint and the rest to one half. -/
private def center (x : Point n) (s : Finset (Fin n)) : Point n := fun i =>
  if i ∈ free x then (if i ∈ s then 3 * x i - 1 else 1 / 2) else x i

private theorem center_mesh {x : Point n} (hx : OnMesh 2 x) (s : Finset (Fin n)) :
    OnMesh 1 (center x s) := by
  intro i
  by_cases hi : i ∈ free x
  · rw [center, if_pos hi]
    by_cases hs : i ∈ s
    · rw [if_pos hs]
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj⟩ := ((hx i).resolve_left h0).resolve_left h1
      rw [hj]
      have hj' : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj' with h | h
      · left
        norm_num [h]
      · right
        left
        norm_num [h]
    · refine Or.inr (Or.inr ⟨0, ?_⟩)
      norm_num [hs]
  · rw [center, if_neg hi]
    by_cases h0 : x i = 0
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by
        by_contra h1
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩)))

private theorem center_free (x : Point n) (s : Finset (Fin n)) :
    (free x).card - s.card ≤ (free (center x s)).card := by
  refine (Finset.le_card_sdiff s (free x)).trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨hi, hs⟩ := Finset.mem_sdiff.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  norm_num [center, hi, hs]

/-- Each free coordinate is rounded once and appears as one half twice. -/
private theorem center_mean (x : Point n) {t q : Finset (Fin n)} (hq : q ⊆ t) :
    (1 / 3 : ℝ) • center x (free x \ t) +
      (2 / 3 : ℝ) • ((1 / 2 : ℝ) • center x q + (1 / 2 : ℝ) • center x (t \ q)) = x := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, center, Finset.mem_sdiff]
  by_cases hi : i ∈ free x
  · by_cases h : i ∈ q
    · simp [hi, h, hq h]
      ring
    · by_cases ht : i ∈ t <;> simp [hi, h, ht] <;> ring
  · simp [hi]
    ring

/-- Any thirds point with at least `3k/2` free coordinates is covered. -/
theorem Covered.thirds {n k : ℕ} {A : Set (Point n)} (h : Covered A k) (x : Point n)
    (hx : OnMesh 2 x) (hk : 3 * k ≤ 2 * (free x).card) : x ∈ convexHull ℝ A := by
  -- Leave k coordinates free in the first center. Split these k coordinates
  -- as evenly as possible between the other two rounding groups.
  obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq (show k ≤ (free x).card by omega)
  obtain ⟨q, hq, hqcard⟩ := Finset.exists_subset_card_eq (show k / 2 ≤ t.card by omega)
  have cover (s : Finset (Fin n)) (hs : k ≤ (free x).card - s.card) :
      center x s ∈ convexHull ℝ A :=
    h _ (center_mesh hx s) (hs.trans (center_free x s))
  have hp := cover (free x \ t) (by rw [Finset.card_sdiff_of_subset ht]; omega)
  have hq' := cover q (by omega)
  have hr := cover (t \ q) (by rw [Finset.card_sdiff_of_subset hq]; omega)
  have hc := convex_convexHull ℝ A
  rw [← center_mean x hq]
  exact hc hp (hc hq' hr (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

end
end CubeCrossing
