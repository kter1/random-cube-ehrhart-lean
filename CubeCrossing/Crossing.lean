import CubeCrossing.Comparisons
import CubeCrossing.Dichotomy
import CubeCrossing.Increment

/-!
# Two ordered, permanent crossings on a finite interval

The thresholds are the first successes on the interval. The estimates at each
threshold use its predecessor, so the errors do not accumulate with the ranks.
-/

namespace CubeCrossing
open Polynomial

private theorem first_success (E : ℕ → Prop) {lo hi : ℕ}
    (h : lo ≤ hi) (start : ¬ E lo) (finish : E hi)
    (step : ∀ m, lo ≤ m → m < hi → E m → E (m+1)) :
    ∃ k, lo < k ∧ k ≤ hi ∧ ¬ E (k-1) ∧ ∀ m, lo ≤ m → m ≤ hi → (E m ↔ k ≤ m) := by
  classical
  have ex : ∃ m, lo ≤ m ∧ E m := ⟨hi, h, finish⟩
  let k := Nat.find ex
  have hk : lo ≤ k ∧ E k := Nat.find_spec ex
  have hlt : lo < k := hk.1.lt_of_ne (fun e => start (e.symm ▸ hk.2))
  refine ⟨k, hlt, Nat.find_min' ex ⟨h, finish⟩, ?_, ?_⟩
  · intro hp
    have : k ≤ k-1 := Nat.find_min' ex ⟨by omega, hp⟩
    omega
  · intro m hm hm'
    refine ⟨fun em => Nat.find_min' ex ⟨hm, em⟩, fun hkm => ?_⟩
    clear hm
    induction m, hkm using Nat.le_induction with
    | base => exact hk.2
    | succ m hm ih => exact step m (by omega) (by omega) (ih (by omega))

/-- The two properties on a chain of integer polynomials, including the exact
root multiset before the second crossing. -/
structure Crossings (P : ℕ → ℤ[X]) (lo hi k₁ k₂ : ℕ) : Prop where
  start : lo < k₁
  ordered : k₁ < k₂
  finish : k₂ ≤ hi
  lc : ∀ m, lo ≤ m → m ≤ hi → (StrictLC (P m) ↔ k₁ ≤ m)
  real : ∀ m, lo ≤ m → m ≤ hi → (SimpleNegative (realPoly (P m)) ↔ k₂ ≤ m)
  pair : ∀ m, lo ≤ m → m < k₂ → OnePair (realPoly (P m))

variable {P : ℕ → ℤ[X]} {n lo hi k₁ k₂ : ℕ} {S ε : ℝ}

theorem Crossings.unique {j₁ j₂ : ℕ} (h : Crossings P lo hi k₁ k₂)
    (g : Crossings P lo hi j₁ j₂) : k₁ = j₁ ∧ k₂ = j₂ := by
  have h1 := h.start
  have h2 := h.ordered
  have h3 := h.finish
  have g1 := g.start
  have g2 := g.ordered
  have g3 := g.finish
  have lc (m : ℕ) (l : lo ≤ m) (r : m ≤ hi) :=
    (h.lc m l r).symm.trans (g.lc m l r)
  have rr (m : ℕ) (l : lo ≤ m) (r : m ≤ hi) :=
    (h.real m l r).symm.trans (g.real m l r)
  constructor
  · exact le_antisymm ((lc j₁ (by omega) (by omega)).mpr le_rfl)
      ((lc k₁ (by omega) (by omega)).mp le_rfl)
  · exact le_antisymm ((rr j₂ (by omega) g3).mpr le_rfl)
      ((rr k₂ (by omega) h3).mp le_rfl)

theorem Crossings.last_step (h : Crossings P lo hi k₁ k₂) :
    OnePair (realPoly (P (k₂-1))) ∧ SimpleNegative (realPoly (P k₂)) := by
  have := h.start
  have := h.ordered
  exact ⟨h.pair _ (by omega) (by omega), (h.real k₂ (by omega) h.finish).mpr le_rfl⟩

/-- Explicit bounds in normalized linear-coefficient units. -/
structure Location (P : ℕ → ℤ[X]) (S ε : ℝ) (k₁ k₂ : ℕ) : Prop where
  lc_lower : 1 - ε < a (P k₁) S
  lc_upper : a (P k₁) S ≤ 1 + ε + 1/S
  real_lower : 2 - 4*ε < a (P k₂) S
  real_upper : a (P k₂) S ≤ 2 + 2*ε + 1/S

/-- Finite deterministic one-crossing theorem. No monotonicity or root count
is assumed. Only the lower endpoint, upper endpoint, pointwise estimates
and bounds for individual insertions are used. -/
theorem one_crossing (hn : 3 ≤ n) (hS : 3 < S) (he : ε ≤ 1/20)
    (interval : lo ≤ hi)
    (rank : ∀ m, lo ≤ m → m ≤ hi → AtRank (P m) n S ε)
    (step : ∀ m, lo ≤ m → m < hi → Insertion (P m) (P (m+1)) S)
    (start : a (P lo) S ≤ 1/2) (finish : 5/2 ≤ a (P hi) S) :
    ∃ k₁ k₂, Crossings P lo hi k₁ k₂ ∧ Location P S ε k₁ k₂ := by
  have hs : 0 < S := by linarith
  have hstep : 1/S < 1/3 := by rw [div_lt_iff₀ hs]; linarith
  have h0 := rank lo le_rfl interval
  have hM := rank hi interval le_rfl
  obtain ⟨i, il, ir, ip, hi₁⟩ := first_success (fun m => StrictLC (P m)) interval
    (fun h => by linarith only [start, he, lc_lower hn hs h0 h])
    (lc_upper hn hs hM (by linarith))
    (fun m l r => lc_persists hn hs he (rank m l r.le)
      (rank (m+1) (by omega) r) (step m l r))
  obtain ⟨j, jl, jr, jp, hi₂⟩ := first_success (fun m => Dip (P m) S) interval
    (fun h => by linarith only [start, he, dip_lower h0 h])
    (dip_upper hM (by linarith))
    (fun m l r => dip_persists hs (step m l r))
  have iu : a (P i) S ≤ 1 + ε + 1/S := by
    have prev : a (P (i-1)) S ≤ 1 + ε :=
      le_of_not_gt (fun ha => ip (lc_upper hn hs (rank _ (by omega) (by omega)) ha))
    have eq := (step (i-1) (by omega) (by omega)).linear
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at eq
    linarith only [eq, prev]
  have ju : a (P j) S ≤ 2 + 2*ε + 1/S := by
    have prev : a (P (j-1)) S ≤ 2 + 2*ε :=
      le_of_not_gt (fun ha => jp (dip_upper (rank _ (by omega) (by omega)) ha))
    have eq := (step (j-1) (by omega) (by omega)).linear
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at eq
    linarith only [eq, prev]
  have ij : i < j := by
    by_contra! hji
    have hd := dip_lower (rank i il.le ir) ((hi₂ i il.le ir).mpr hji)
    linarith only [iu, he, hstep, hd]
  refine ⟨i, j, ⟨il, ij, jr, hi₁, ?_, ?_⟩, ?_⟩
  · intro m l r
    exact (simple_iff_dip hn hS he (rank m l r)).trans (hi₂ m l r)
  · intro m l r
    have hm := r.le.trans jr
    exact (no_dip hn hS he (rank m l hm) (fun hd => r.not_ge ((hi₂ m l hm).mp hd))).2
  · exact ⟨lc_lower hn hs (rank i il.le ir) ((hi₁ i il.le ir).mpr le_rfl), iu,
      dip_lower (rank j jl.le jr) ((hi₂ j jl.le jr).mpr le_rfl), ju⟩

end CubeCrossing
