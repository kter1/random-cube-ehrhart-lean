import CubeCrossing.Packaging
import CubeCrossing.ConeHull
import CubeCrossing.Tilt

/-! # The forward and reversed missing-point counts

At height m, the forward codes enumerate the mesh words outside the hull.
At height m+2, subtract one from each coordinate of a reverse code.
These shifted words belong to the same alphabet. An injection suffices
in this direction.
-/

namespace CubeCrossing.Cone
noncomputable section
open Finset

variable {n m k : ℕ} {B : Finset (Point n)}

private abbrev Word (n m : ℕ) := Fin n → Fin (m+1)

private def encode (y : Word n m) : Space n := (m, fun i => (y i).val)

private theorem encode_injective : Function.Injective (@encode n m) := by
  intro u v h
  funext i
  apply Fin.ext
  have h' : ((u i).val : ℝ) = (v i).val := congrArg (fun x => x.2 i) h
  exact_mod_cast h'

private theorem encode_integral (y : Word n m) : Integral (encode y) := by
  exact ⟨⟨m, by simp [encode]⟩, fun i => ⟨(y i).val, by simp [encode]⟩⟩

private theorem encode_box (y : Word n m) : Box (encode y) := by
  refine ⟨Nat.cast_nonneg _, fun i => ⟨Nat.cast_nonneg _, ?_⟩⟩
  change ((y i).val : ℝ) ≤ m
  exact_mod_cast Nat.le_of_lt_succ (y i).isLt

private theorem finite_digit {t : ℝ} (ht : ∃ a : ℤ, t = a) (h₀ : 0 ≤ t) (h₁ : t ≤ m) :
    ∃ j : Fin (m+1), t = j.val := by
  obtain ⟨a,rfl⟩ := ht
  have ha : 0 ≤ a := by exact_mod_cast h₀
  have hb : a ≤ (m:ℤ) := by exact_mod_cast h₁
  exact ⟨⟨a.toNat, by omega⟩, by
    change (a:ℝ) = (a.toNat:ℝ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha]⟩

private theorem forward_word (c : Codes B) (p : Fibre n c.deg m) :
    ∃ y : Word n m, c.f p.val = encode y := by
  obtain ⟨hI,hB,_⟩ := c.forward p.val
  have ht : (c.f p.val).1 = m := by rw [c.ht, p.property]
  choose y hy using fun i =>
    finite_digit (hI.2 i) (hB.2 i).1 ((hB.2 i).2.trans_eq ht)
  exact ⟨y, Prod.ext ht (funext hy)⟩

open scoped Classical in
private def missing (B : Finset (Point n)) (m : ℕ) : Finset (Word n m) :=
  univ.filter (fun y => ¬ Good B (encode y))

private theorem codes_missing (c : Codes B) (m : ℕ) :
    losses n c.deg m = ((missing B m).card : ℝ) := by
  classical
  letI : Finite c.Atom := c.finite
  letI := Fintype.ofFinite (Fibre n c.deg m)
  choose e he using forward_word (m := m) c
  rw [losses, Nat.card_eq_fintype_card, ← card_univ, Nat.cast_inj]
  refine card_bij (fun p _ => e p) ?_ ?_ ?_
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _, by rw [← he p]; exact (c.forward _).2.2⟩
  · intro p _ q _ h
    exact Subtype.ext (c.inj ((he p).trans ((congrArg encode h).trans (he q).symm)))
  · intro y hy
    obtain ⟨q,hq⟩ := c.cover _ (encode_integral y) (encode_box y) (mem_filter.mp hy).2
    have hh : c.deg q.1 + ∑ i, q.2 i = m := by
      have h := c.ht q
      rw [hq] at h
      exact Nat.cast_injective (R := ℝ) h.symm
    exact ⟨⟨q,hh⟩, mem_univ _, encode_injective ((he ⟨q,hh⟩).symm.trans hq)⟩

private theorem mesh_digit {r : ℕ} {t : ℝ} :
    (t = 0 ∨ t = 1 ∨ ∃ j : Fin r, t = ((j.val:ℝ)+1) / ((r:ℝ)+1)) ↔
      ∃ j : Fin (r+1+1), t = (j.val:ℝ) / ((r:ℝ)+1) := by
  constructor
  · rintro (rfl | rfl | ⟨j,rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨⟨r+1, by omega⟩, by simp [div_self (by positivity : (r:ℝ)+1 ≠ 0)]⟩
    · exact ⟨⟨j.val+1, by omega⟩, by simp⟩
  · rintro ⟨j,rfl⟩
    by_cases h : j.val = 0
    · left; simp [h]
    by_cases h' : j.val = r+1
    · right; left; simp [h', div_self (by positivity : (r:ℝ)+1 ≠ 0)]
    right; right
    refine ⟨⟨j.val-1, by omega⟩, ?_⟩
    simp [Nat.cast_sub (by omega : 1 ≤ j.val)]

open scoped Classical in
private theorem kept_card (hb : ∀ w ∈ B, Binary w) (m : ℕ) :
    ((univ.filter (fun y : Word n m => Good B (encode y))).card : ℤ) = lattice B m := by
  classical
  cases m with
  | zero =>
    have hg (y : Word n 0) : Good B (encode y) := by
      have he : encode y = 0 := by
        refine Prod.ext (by simp [encode]) ?_
        funext i
        simp [encode]
      exact ⟨0, le_rfl, by rw [he, map_zero], map_zero _⟩
    simp [hg, lattice, Word]
  | succ r =>
    let g (y : Word n (r+1)) : Point n := fun i => ((y i).val:ℝ) / ((r:ℝ)+1)
    have hg (y : Word n (r+1)) :
        Good B (encode y) ↔ g y ∈ convexHull ℝ (B : Set (Point n)) := by
      rw [good_iff hb (by simp [encode]; positivity)]
      simp only [encode, g, Nat.cast_add_one]
    rw [lattice, Int.ofNat_inj]
    refine card_bij (fun y _ => g y) ?_ ?_ ?_
    · intro y hy
      exact mem_points.mpr ⟨fun i => mesh_digit.mpr ⟨y i,rfl⟩, (hg y).mp (mem_filter.mp hy).2⟩
    · intro y _ w _ h
      funext i
      have hi := (div_left_inj' (by positivity : (r:ℝ)+1 ≠ 0)).mp
        (show ((y i).val:ℝ)/((r:ℝ)+1) = ((w i).val:ℝ)/((r:ℝ)+1) from congrFun h i)
      exact Fin.ext (Nat.cast_injective (R := ℝ) hi)
    · intro x hx
      obtain ⟨hm,hx'⟩ := mem_points.mp hx
      choose y hy using fun i => mesh_digit.mp (hm i)
      have he : x = g y := funext hy
      exact ⟨y, mem_filter.mpr ⟨mem_univ _, (hg y).mpr (he ▸ hx')⟩, he.symm⟩

/-- The forward code count is exactly the missing lattice count, also at m = 0. -/
theorem Codes.count (c : Codes B) (hb : ∀ w ∈ B, Binary w) (m : ℕ) :
    losses n c.deg m = ((m:ℝ)+1)^n - (lattice B m : ℝ) := by
  classical
  have hs := card_filter_add_card_filter_not (s := univ)
    (fun y : Word n m => Good B (encode y))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hs
  rw [codes_missing c m, ← kept_card hb m, eq_sub_iff_add_eq, add_comm]
  unfold missing
  exact_mod_cast hs

private theorem missing_bad (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) (hk : (k:ℝ) ≤ 11/50 * (n:ℝ)) (hm : 0 < m) :
    missing B m ⊆ bad n m := by
  classical
  intro y hy
  rw [bad, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  by_contra! h
  apply (mem_filter.mp hy).2
  have hp : 0 < (encode y).1 := Nat.cast_pos.mpr hm
  apply (good_iff hb hp).mpr
  apply hc.contains
  · intro i
    exact ⟨div_nonneg ((encode_box y).2 i).1 hp.le,
      (div_le_one hp).mpr ((encode_box y).2 i).2⟩
  · exact hk.trans h

theorem Codes.bad_forward (c : Codes B) (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) (hk : (k:ℝ) ≤ 11/50 * (n:ℝ))
    {m : ℕ} (hm : 2 ≤ m) : losses n c.deg m ≤ ((bad n m).card : ℝ) := by
  rw [codes_missing c m]
  exact_mod_cast card_le_card (missing_bad hb hc hk (show 0 < m by omega))

private def shifted (y : Word n m) : Space n :=
  ((m:ℝ)+2, fun i => ((y i).val:ℝ)+1)

private theorem inner_digit {t : ℝ} (ht : ∃ a : ℤ, t = a)
    (h₀ : 0 < t) (h₁ : t < (m:ℝ)+2) :
    ∃ j : Fin (m+1), t = (j.val:ℝ)+1 := by
  obtain ⟨a,rfl⟩ := ht
  have ha : 0 < a := by exact_mod_cast h₀
  have hb : a < (m:ℤ)+2 := by exact_mod_cast h₁
  have hl : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hu : (a:ℝ) ≤ m+1 := by exact_mod_cast (show a ≤ (m:ℤ)+1 by omega)
  have he : ∃ b : ℤ, (a:ℝ) - 1 = b := ⟨a-1, by push_cast; rfl⟩
  obtain ⟨j,hj⟩ := finite_digit (m := m) he (by linarith) (by linarith)
  exact ⟨j, by linarith⟩

private abbrev Reverse (c : Codes B) (m : ℕ) := Fibre n (fun a => n-1-c.deg a) m

private theorem reverse_word (c : Codes B) (p : Reverse c m) :
    ∃ y : Word n m, c.g p.val = shifted y := by
  obtain ⟨hI,hB,_⟩ := c.reverse p.val
  have ht : (c.g p.val).1 = (m:ℝ)+2 := by
    rw [c.revHt, p.property]
    push_cast
    rfl
  choose y hy using fun i =>
    inner_digit (hI.2 i) (hB.2 i).1 ((hB.2 i).2.trans_eq ht)
  exact ⟨y, Prod.ext ht (funext hy)⟩

/-- A shift by one increases both distances to opposite faces by one. -/
private theorem shifted_sum (y : Word n m) :
    (∑ i, 2 * min ((shifted y).2 i) ((shifted y).1 - (shifted y).2 i)) =
      (∑ i, 2 * min ((y i).val:ℝ) (m - ((y i).val:ℝ))) + 2*n := by
  have h (i : Fin n) : 2 * min ((shifted y).2 i) ((shifted y).1 - (shifted y).2 i) =
      2 * min ((y i).val:ℝ) (m - ((y i).val:ℝ)) + 2 := by
    dsimp only [shifted]
    rw [show (m:ℝ)+2-((y i).val+1) = m - ((y i).val:ℝ)+1 by ring, min_add_add_right]
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (n:ℝ)]

private theorem reverse_gap (c : Codes B) (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) {p : Reverse c m} {y : Word n m}
    (he : c.g p.val = shifted y) :
    (∑ i, 2 * min ((y i).val:ℝ) (m - ((y i).val:ℝ))) + 2*n ≤ (k:ℝ) * (m+2) := by
  obtain ⟨_,ho,hi⟩ := c.reverse p.val
  rw [he] at ho hi
  rw [← shifted_sum]
  exact le_of_not_gt (fun hs => hi (tent_interior hb hc ho.1 ho.2 hs))

private theorem scale_digit_sum (hm : 0 < m) (y : Word n m) :
    (∑ i, digit m (y i)) * (m:ℝ) =
      ∑ i, 2 * min ((y i).val:ℝ) (m - ((y i).val:ℝ)) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [digit, mul_assoc, min_mul_of_nonneg _ _ hp.le, sub_mul, one_mul,
    div_mul_cancel₀ _ hp.ne']

theorem Codes.bad_reverse (c : Codes B) (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) (hk : (k:ℝ) ≤ 11/50 * (n:ℝ)) (hn : 1 ≤ n)
    {m : ℕ} (hm : 2 ≤ m) :
    losses n (fun a => n-1-c.deg a) m ≤ ((bad n m).card : ℝ) := by
  classical
  letI : Finite c.Atom := c.finite
  letI := Fintype.ofFinite (Reverse c m)
  choose e he using reverse_word (m := m) c
  change (Nat.card (Reverse c m) : ℝ) ≤ _
  rw [Nat.card_eq_fintype_card, ← card_univ, Nat.cast_le]
  refine card_le_card_of_injOn e ?_ ?_
  · intro p _
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra! h
    have hg := reverse_gap c hb hc (p := p) (he p)
    rw [← scale_digit_sum (by omega : 0 < m)] at hg
    have hh := mul_le_mul_of_nonneg_right (hk.trans h) (Nat.cast_nonneg (α := ℝ) m)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hg, hh, hk, hn']
  · intro p _ q _ h
    exact Subtype.ext (c.revInj ((he p).trans ((congrArg shifted h).trans (he q).symm)))

/-- At heights two and three every word in the open cube has strictly
more than the required tent sum. No reverse code has degree zero or one. -/
theorem Codes.rev_zero (c : Codes B) (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) (hk : (k:ℝ) ≤ 11/50 * (n:ℝ)) (hn : 1 ≤ n)
    {m : ℕ} (hm : m ≤ 1) : losses n (fun a => n-1-c.deg a) m = 0 := by
  have hempty : IsEmpty (Reverse c m) := by
    constructor
    intro p
    obtain ⟨y,he⟩ := reverse_word c p
    have hg := reverse_gap c hb hc (p := p) he
    have hs : 0 ≤ ∑ i, 2 * min ((y i).val:ℝ) (m - ((y i).val:ℝ)) := by
      apply sum_nonneg
      intro i _
      exact mul_nonneg (by norm_num)
        (le_min (Nat.cast_nonneg _) (sub_nonneg.mpr ((encode_box y).2 i).2))
    have hm' : (m:ℝ) ≤ 1 := by exact_mod_cast hm
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hg, hs, hh, hk, hn']
  change (Nat.card (Reverse c m) : ℝ) = 0
  simp

end
end CubeCrossing.Cone
