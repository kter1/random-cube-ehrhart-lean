import CubeCrossing.Lift

/-! # Canonical nonnegative lifts

First minimize the cost, then successively minimize each coordinate in a fixed
order. At each step, replacements of a supported subvector by a competitor
with the same lift preserve all previously minimized objectives.
-/

namespace CubeCrossing.Cone
noncomputable section
open Finset

variable {n : ℕ}

def supp (a : Vertex n → ℝ) : Finset (Vertex n) :=
  univ.filter (fun v => a v ≠ 0)

def On (s : Finset (Vertex n)) (a : Vertex n → ℝ) : Prop :=
  ∀ v, v ∉ s → a v = 0

private theorem small_multiple {a b : Vertex n → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : On (supp a) b) : ∃ t : ℝ, 0 < t ∧ 0 ≤ a - t • b := by
  classical
  have aux (s : Finset (Vertex n)) : ∃ t : ℝ, 0 < t ∧ ∀ v ∈ s, t * b v ≤ a v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert v s _ ih =>
      obtain ⟨t, ht, ht'⟩ := ih
      have one : ∃ u : ℝ, 0 < u ∧ u * b v ≤ a v := by
        rcases (show 0 ≤ b v from hb v).eq_or_lt with h | h
        · exact ⟨1, one_pos, by rw [← h, mul_zero]; exact ha v⟩
        have hv : v ∈ supp a := by
          by_contra hn
          exact h.ne' (hs v hn)
        have pos : 0 < a v := lt_of_le_of_ne (ha v) (mem_filter.mp hv).2.symm
        exact ⟨a v / b v, div_pos pos h, (div_mul_cancel₀ (a v) h.ne').le⟩
      obtain ⟨u, hu, hu'⟩ := one
      refine ⟨min t u, lt_min ht hu, ?_⟩
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hb w)).trans hu'
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hb w)).trans (ht' w hw)
  obtain ⟨t, ht, ht'⟩ := aux univ
  exact ⟨t, ht, sub_nonneg.mpr (fun v => ht' v (mem_univ _))⟩

private structure Family (S : (Vertex n → ℝ) → Prop) : Prop where
  positive : ∀ a, S a → 0 ≤ a
  has : ∀ x, 0 ≤ x → ∃ a, 0 ≤ a ∧ lift n a = lift n x ∧ S a
  compact : ∀ x, 0 ≤ x → IsCompact {a | S a ∧ lift n a = lift n x}
  hereditary : ∀ a b, S a → 0 ≤ b → On (supp a) b → S b
  replace : ∀ a b c (t : ℝ), S a → S b → S c → lift n b = lift n c →
    0 ≤ t → 0 ≤ a - t • b → S (a - t • b + t • c)

private theorem baseFamily (n : ℕ) : Family (fun a : Vertex n → ℝ => 0 ≤ a) where
  positive _ h := h
  has x hx := ⟨x, hx, rfl, hx⟩
  hereditary _ _ _ hb _ := hb
  replace _ _ _ _ _ _ hc _ ht ha := add_nonneg ha (smul_nonneg ht hc)
  compact x _ := by
    let y : Vertex n → ℝ := fun _ => (lift n x).1
    have eq : {a | 0 ≤ a ∧ lift n a = lift n x} =
        Set.Icc 0 y ∩ {a | lift n a = lift n x} := by
      ext a
      constructor
      · rintro ⟨ha, he⟩
        refine ⟨⟨ha, ?_⟩, he⟩
        intro v
        change a v ≤ (lift n x).1
        rw [← he, height]
        exact single_le_sum (f := a) (fun w _ => ha w) (mem_univ v)
      · exact fun h => ⟨h.1.1, h.2⟩
    rw [eq]
    exact isCompact_Icc.inter_right
      (isClosed_eq (lift n).continuous_of_finiteDimensional continuous_const)

private def refineBy (S : (Vertex n → ℝ) → Prop) (f : (Vertex n → ℝ) →ₗ[ℝ] ℝ)
    (a : Vertex n → ℝ) : Prop :=
  S a ∧ ∀ b, S b → lift n a = lift n b → f a ≤ f b

private theorem exchange_lift (a b c : Vertex n → ℝ) (t : ℝ) (h : lift n b = lift n c) :
    lift n (a - t • b + t • c) = lift n a := by
  rw [map_add, map_sub, map_smul, map_smul, h, sub_add_cancel]

private theorem refine_eq {S : (Vertex n → ℝ) → Prop} {f : (Vertex n → ℝ) →ₗ[ℝ] ℝ}
    {a b : Vertex n → ℝ} (ha : refineBy S f a) (hb : refineBy S f b)
    (h : lift n a = lift n b) : f a = f b :=
  le_antisymm (ha.2 b hb.1 h) (hb.2 a ha.1 h.symm)

private theorem Family.refine {S : (Vertex n → ℝ) → Prop} (h : Family S)
    (f : (Vertex n → ℝ) →ₗ[ℝ] ℝ) : Family (refineBy S f) := by
  have hf := f.continuous_of_finiteDimensional
  have has (x : Vertex n → ℝ) (hx : 0 ≤ x) :
      ∃ a, 0 ≤ a ∧ lift n a = lift n x ∧ refineBy S f a := by
    obtain ⟨b, _, he, hb⟩ := h.has x hx
    obtain ⟨a, ⟨ha, he'⟩, hm⟩ :=
      (h.compact x hx).exists_isMinOn ⟨b, hb, he⟩ hf.continuousOn
    exact ⟨a, h.positive a ha, he', ha, fun c hc hl => hm ⟨hc, hl.symm.trans he'⟩⟩
  refine ⟨fun a ha => h.positive a ha.1, has, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, _, hl, hb⟩ := has x hx
    have eq : {a | refineBy S f a ∧ lift n a = lift n x} =
        {a | S a ∧ lift n a = lift n x} ∩ {a | f a = f b} := by
      ext a
      constructor
      · rintro ⟨ha, he⟩
        exact ⟨⟨ha.1, he⟩, refine_eq ha hb (he.trans hl.symm)⟩
      · rintro ⟨⟨ha, he⟩, heq⟩
        exact ⟨⟨ha, fun c hc he' => heq.le.trans (hb.2 c hc
          (hl.trans (he.symm.trans he')))⟩, he⟩
    rw [eq]
    exact (h.compact x hx).inter_right (isClosed_eq hf continuous_const)
  · intro a b ha hb hs
    have hb' := h.hereditary a b ha.1 hb hs
    refine ⟨hb', ?_⟩
    intro c hc he
    obtain ⟨t, ht, ht'⟩ := small_multiple (h.positive a ha.1) hb hs
    have hm := ha.2 _ (h.replace a b c t ha.1 hb' hc he ht.le ht') (exchange_lift a b c t he).symm
    rw [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hm
    exact (mul_le_mul_iff_right₀ ht).mp (by linarith only [hm])
  · intro a b c t ha hb hc he ht ht'
    refine ⟨h.replace a b c t ha.1 hb.1 hc.1 he ht ht', ?_⟩
    intro d hd he'
    rw [map_add, map_sub, map_smul, map_smul, refine_eq hb hc he, sub_add_cancel]
    exact ha.2 d hd ((exchange_lift a b c t he).symm.trans he')

private theorem break_ties {S : (Vertex n → ℝ) → Prop} (h : Family S)
    (s : Finset (Vertex n)) :
    ∃ T, Family T ∧ (∀ a, T a → S a) ∧
      ∀ a b, T a → T b → lift n a = lift n b → ∀ v ∈ s, a v = b v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, h, fun _ hs => hs, fun _ _ _ _ _ _ hv => (notMem_empty _ hv).elim⟩
  | @insert v s _ ih =>
    obtain ⟨T, hT, sub, eq⟩ := ih
    let f : (Vertex n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v
    refine ⟨refineBy T f, hT.refine f, fun a ha => sub a ha.1, ?_⟩
    intro a b ha hb he w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact refine_eq ha hb he
    · exact eq a b ha.1 hb.1 he w hw

/-- Every feasible fiber has a unique selected representative. The selected
representatives minimize the external mass and form a hereditary family. -/
theorem optimal {n : ℕ} (B : Finset (Point n)) :
    ∃ best : (Vertex n → ℝ) → Prop,
      (∀ a, 0 ≤ a → ∃ b, 0 ≤ b ∧ lift n b = lift n a ∧ best b) ∧
      (∀ a b, best a → best b → lift n a = lift n b → a = b) ∧
      (∀ a b, best a → 0 ≤ b → On (supp a) b → best b) ∧
      (∀ a b, best a → 0 ≤ b → lift n a = lift n b → cost B a ≤ cost B b) ∧
      (∀ a, best a → 0 ≤ a) := by
  obtain ⟨T, hT, sub, eq⟩ := break_ties ((baseFamily n).refine (cost B)) univ
  exact ⟨T, hT.has, fun a b ha hb he => funext fun v => eq a b ha hb he v (mem_univ v),
    hT.hereditary, fun a b ha hb he => (sub a ha).2 b hb he, hT.positive⟩

end
end CubeCrossing.Cone
