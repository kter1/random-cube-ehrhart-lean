import CubeCrossing.Codes
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! # Half-open fundamental parallelepipeds and their integral points

The choice of sides puts an integer coordinate either at zero or at one
in its fundamental interval. Complementing all coordinates exchanges
the two side conventions, and the two heights sum to n+1.
-/

namespace CubeCrossing.Cone
noncomputable section

variable {n : ℕ} {B : Finset (Point n)}

namespace Partition

private theorem int_add {x y : Space n} (hx : Integral x) (hy : Integral y) :
    Integral (x+y) := by
  obtain ⟨⟨a,ha⟩,hx⟩ := hx
  obtain ⟨⟨b,hb⟩,hy⟩ := hy
  refine ⟨⟨a+b, by simp [ha,hb]⟩, fun i => ?_⟩
  obtain ⟨u,hu⟩ := hx i
  obtain ⟨v,hv⟩ := hy i
  exact ⟨u+v, by simp [hu,hv]⟩

private theorem int_sub {x y : Space n} (hx : Integral x) (hy : Integral y) :
    Integral (x-y) := by
  obtain ⟨⟨a,ha⟩,hx⟩ := hx
  obtain ⟨⟨b,hb⟩,hy⟩ := hy
  refine ⟨⟨a-b, by simp [ha,hb]⟩, fun i => ?_⟩
  obtain ⟨u,hu⟩ := hx i
  obtain ⟨v,hv⟩ := hy i
  exact ⟨u-v, by simp [hu,hv]⟩

private theorem cast_floor {x : ℝ} (h : ∃ k : ℤ, x = k) (hx : 0 ≤ x) :
    (⌊x⌋₊ : ℝ) = x := by
  obtain ⟨k,rfl⟩ := h
  have hk : 0 ≤ k := by exact_mod_cast hx
  have he : (k:ℝ) = (k.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk).symm
  rw [he, Nat.floor_natCast]

private theorem open_height {x : Space n} (hn : 1 ≤ n) (h : Integral x)
    (hx : OpenBox x) : 2 ≤ x.1 := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb⟩ := h.2 i
  obtain ⟨h1,h2⟩ := hx.2 i
  rw [hb] at h1
  rw [ha,hb] at h2
  have : 0 < b := by exact_mod_cast h1
  have : b < a := by exact_mod_cast h2
  rw [ha]
  exact_mod_cast (by omega : 2 ≤ a)

private def vec (m : Shifts n) : Axis n → ℝ := fun i => m i

variable (p : Partition B)

private theorem sum_height (c : p.Cell) (a : Axis n → ℝ) :
    (p.T c a).1 = ∑ i, a i := by
  obtain ⟨v,hv⟩ := p.rays c
  simp [hv a, Prod.fst_sum, ray]

private theorem int_vec (c : p.Cell) (m : Shifts n) : Integral (p.T c (vec m)) := by
  obtain ⟨v,hv⟩ := p.rays c
  refine ⟨⟨∑ i, (m i:ℤ), by simp [sum_height, vec]⟩, fun j => ?_⟩
  refine ⟨∑ i, (if (v i).val j = 1 then (m i:ℤ) else 0), ?_⟩
  rw [hv, Prod.snd_sum, Finset.sum_apply, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases (v i).property j with hi | hi <;> simp [ray, vec, hi]

/-- The remainder of an integer point after removing its whole rays. -/
private structure Atom where
  c : p.Cell
  a : Axis n → ℝ
  left : Side (p.dir c) a
  right : Side (-p.dir c) (1-a)
  integral : Integral (p.T c a)

private def atPoint (u : p.Atom) : Space n := p.T u.c u.a

private def deg (u : p.Atom) : ℕ := ⌊(p.atPoint u).1⌋₊

private theorem deg_cast (u : p.Atom) : (p.deg u : ℝ) = (p.atPoint u).1 :=
  cast_floor u.integral.1 (p.forward _ _ u.left).1.1

private theorem int_compl (u : p.Atom) : Integral (p.T u.c (1-u.a)) := by
  have h : vec (1 : Shifts n) = 1 := by ext i; simp [vec]
  rw [map_sub, ← h]
  exact int_sub (p.int_vec u.c _) u.integral

private theorem compl_height (u : p.Atom) :
    (p.T u.c (1-u.a)).1 = ((n:ℝ)+1) - p.deg u := by
  rw [p.deg_cast, atPoint, sum_height, sum_height]
  simp [Finset.sum_sub_distrib, Axis]

private theorem deg_lt (hn : 1 ≤ n) (u : p.Atom) : p.deg u < n := by
  have h := open_height hn (p.int_compl u) (p.backward _ _ u.right).1
  rw [p.compl_height] at h
  have : (p.deg u : ℝ) < n := by linarith
  exact_mod_cast this

private theorem atoms_finite (hn : 1 ≤ n) : Finite p.Atom := by
  have hv (u : p.Atom) : Box (p.atPoint u) := (p.forward _ _ u.left).1
  have hc (u : p.Atom) (i : Fin n) : ⌊(p.atPoint u).2 i⌋₊ < n := by
    refine (Nat.floor_mono ((hv u).2 i).2).trans_lt (p.deg_lt hn u)
  let code : p.Atom → Fin n × (Fin n → Fin n) := fun u =>
    (⟨p.deg u, p.deg_lt hn u⟩, fun i => ⟨_, hc u i⟩)
  apply Finite.of_injective code
  intro u v he
  have hpt : p.atPoint u = p.atPoint v := by
    apply Prod.ext
    · rw [← p.deg_cast, ← p.deg_cast]
      exact congrArg (fun t : Fin n × (Fin n → Fin n) => (t.1.val:ℝ)) he
    · funext i
      have hu : (⌊(p.atPoint u).2 i⌋₊ : ℝ) = (p.atPoint u).2 i :=
        cast_floor (u.integral.2 i) ((hv u).2 i).1
      have hw : (⌊(p.atPoint v).2 i⌋₊ : ℝ) = (p.atPoint v).2 i :=
        cast_floor (v.integral.2 i) ((hv v).2 i).1
      rw [← hu, ← hw]
      exact congrArg (fun t : Fin n × (Fin n → Fin n) => ((t.2 i).val:ℝ)) he
  obtain ⟨hc',ha⟩ := p.unique 1 one_ne_zero u.c v.c u.a v.a
    (by rw [one_smul]; exact u.left) (by rw [one_smul]; exact v.left) hpt
  cases u; cases v
  simp only at hc' ha
  subst_vars
  rfl

private theorem shifted {d a : Axis n → ℝ} (h : Side d a) (m : Shifts n) :
    Side d (a + vec m) := by
  intro i
  have ha := (h i).1
  have hm : 0 ≤ (m i:ℝ) := by positivity
  change 0 ≤ a i + (m i:ℝ) ∧ (a i + (m i:ℝ) = 0 → 0 < d i)
  exact ⟨add_nonneg ha hm, fun he => (h i).2 (by linarith)⟩

private theorem width {d a b : Axis n → ℝ}
    (ha : Side (-d) (1-a)) (hb : Side d b) (i : Axis n) : a i < b i + 1 := by
  have ha' : 0 ≤ 1 - a i := (ha i).1
  have hb' := (hb i).1
  by_contra! hl
  have h1 : 0 < -d i := (ha i).2 (show (1:ℝ) - a i = 0 by linarith)
  have h2 := (hb i).2 (by linarith)
  linarith

private theorem shift_unique {d a b : Axis n → ℝ} {m r : Shifts n}
    (ha : Side d a) (ha' : Side (-d) (1-a)) (hb : Side d b) (hb' : Side (-d) (1-b))
    (he : a + vec m = b + vec r) : a = b ∧ m = r := by
  have hm : m = r := by
    funext i
    have hi : a i + (m i:ℝ) = b i + (r i:ℝ) := congrFun he i
    have h₁ : (r i : ℝ) < m i + 1 := by linarith [width ha' hb i]
    have h₂ : (m i : ℝ) < r i + 1 := by linarith [width hb' ha i]
    have : r i < m i + 1 := by exact_mod_cast h₁
    have : m i < r i + 1 := by exact_mod_cast h₂
    omega
  rw [hm] at he
  exact ⟨add_right_cancel he,hm⟩

private def f (z : p.Atom × Shifts n) : Space n :=
  p.T z.1.c (z.1.a + vec z.2)

private def g (z : p.Atom × Shifts n) : Space n :=
  p.T z.1.c ((1 - z.1.a) + vec z.2)

private theorem f_injective : Function.Injective p.f := by
  rintro ⟨⟨c,a,ha,ha',hia⟩,m⟩ ⟨⟨e,b,hb,hb',hib⟩,r⟩ he
  obtain ⟨rfl,h⟩ := p.unique 1 one_ne_zero c e (a + vec m) (b + vec r)
    (by rw [one_smul]; exact shifted ha m) (by rw [one_smul]; exact shifted hb r) he
  obtain ⟨rfl,rfl⟩ := shift_unique ha ha' hb hb' h
  rfl

private theorem g_injective : Function.Injective p.g := by
  rintro ⟨⟨c,a,ha,ha',hia⟩,m⟩ ⟨⟨e,b,hb,hb',hib⟩,r⟩ he
  obtain ⟨rfl,h⟩ := p.unique (-1) (by norm_num) c e ((1-a) + vec m) ((1-b) + vec r)
    (by rw [neg_one_smul]; exact shifted ha' m)
    (by rw [neg_one_smul]; exact shifted hb' r) he
  obtain ⟨h',rfl⟩ := shift_unique ha' (by simp only [neg_neg,sub_sub_cancel]; exact ha)
    hb' (by simp only [neg_neg,sub_sub_cancel]; exact hb) h
  have : a = b := sub_right_injective h'
  subst b
  rfl

/-- Take the floor on the closed-left side and one less than the ceiling on
the other side, so positive integers there have remainder one. -/
private theorem split_coord {d x : ℝ} (hd : d ≠ 0) (hx : 0 ≤ x) (he : x = 0 → 0 < d) :
    ∃ m : ℕ, 0 ≤ x - m ∧ (x - m = 0 → 0 < d) ∧ 0 ≤ 1 - (x - m) ∧
      (1 - (x - m) = 0 → 0 < -d) := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · have hp : 0 < x := lt_of_le_of_ne hx (fun h => hd.not_ge (he h.symm).le)
    have hc : ⌈x⌉₊ ≠ 0 := fun h => hp.not_ge (Nat.ceil_eq_zero.mp h)
    refine ⟨⌈x⌉₊ - 1, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈x⌉₊),Nat.cast_one]
    have h1 := Nat.le_ceil x
    have h2 := Nat.ceil_lt_add_one hx
    exact ⟨by linarith, by intro; linarith, by linarith, fun _ => neg_pos.mpr hd⟩
  · have hl := Nat.lt_floor_add_one x
    exact ⟨⌊x⌋₊, sub_nonneg.mpr (Nat.floor_le hx), fun _ => hd, by linarith, fun h => by linarith⟩

private theorem f_cover (x : Space n) (h : Integral x) (hb : Box x) (hg : ¬ Good B x) :
    ∃ z, p.f z = x := by
  obtain ⟨c,a,hs,he⟩ := p.cover x hb hg
  choose m hm using fun i => split_coord (p.nz c i) (hs i).1 (hs i).2
  have ha : Side (p.dir c) (a - vec m) := fun i => ⟨(hm i).1, (hm i).2.1⟩
  have ha' : Side (-p.dir c) (1 - (a - vec m)) := fun i => (hm i).2.2
  have hi : Integral (p.T c (a - vec m)) := by
    rw [map_sub,he]
    exact int_sub h (p.int_vec c m)
  refine ⟨(⟨c,a - vec m,ha,ha',hi⟩,m), ?_⟩
  change p.T c ((a - vec m) + vec m) = x
  rwa [sub_add_cancel]

private theorem f_height (z : p.Atom × Shifts n) :
    (p.f z).1 = ((p.deg z.1 + ∑ i, z.2 i : ℕ) : ℝ) := by
  rw [f, map_add, Prod.fst_add, Nat.cast_add, p.deg_cast, p.sum_height _ (vec z.2)]
  simp [atPoint, vec]

private theorem g_height (hn : 1 ≤ n) (z : p.Atom × Shifts n) :
    (p.g z).1 = ((n-1-p.deg z.1 + (∑ i, z.2 i) + 2 : ℕ) : ℝ) := by
  have hlt := p.deg_lt hn z.1
  rw [g, map_add, Prod.fst_add, p.compl_height, p.sum_height _ (vec z.2), Nat.cast_add,
    Nat.cast_add, Nat.cast_sub (by omega : p.deg z.1 ≤ n-1), Nat.cast_sub hn]
  simp only [vec, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sum]
  ring

/-- The complement map exchanges all open and closed sides. An integral
point in an open box has height at least two when n is positive. -/
def codes (hn : 1 ≤ n) : Codes B where
  Atom := p.Atom
  finite := p.atoms_finite hn
  deg := p.deg
  lt := p.deg_lt hn
  f := p.f
  g := p.g
  inj := p.f_injective
  revInj := p.g_injective
  forward z := by
    refine ⟨?_, p.forward _ _ (shifted z.1.left z.2)⟩
    rw [f, map_add]
    exact int_add z.1.integral (p.int_vec _ _)
  reverse z := by
    refine ⟨?_, p.backward _ _ (shifted z.1.right z.2)⟩
    rw [g, map_add]
    exact int_add (p.int_compl z.1) (p.int_vec _ _)
  cover := p.f_cover
  ht := p.f_height
  revHt := p.g_height hn

end Partition
end
end CubeCrossing.Cone
