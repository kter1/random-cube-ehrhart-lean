import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace CubeCrossing

open Polynomial

/-- A monic integer polynomial with all but two degrees accounted for by
distinct roots below `x` cannot have a double root at `x ∈ (-1, 0)`. -/
theorem no_small_double (P : ℤ[X]) (hm : P.Monic) (x : ℝ) (hx : -1 < x) (hx' : x < 0)
    (hr : (P.map (Int.castRingHom ℝ)).eval x = 0)
    (hd : (derivative (P.map (Int.castRingHom ℝ))).eval x = 0)
    (s : Finset ℝ) (hs : ∀ y ∈ s, y < x ∧ (P.map (Int.castRingHom ℝ)).eval y = 0)
    (hdeg : P.natDegree = s.card + 2) : False := by
  have hp : aeval x P = 0 := by
    rw [← eval_map_algebraMap]
    exact hr
  have hd' : aeval x (derivative P) = 0 := by
    rw [← eval_map_algebraMap, ← derivative_map]
    exact hd
  have hint : IsIntegral ℤ x := ⟨P, hm, hp⟩
  -- No integer lies in this interval, so the minimal polynomial has degree at least two.
  have hmin : 2 ≤ (minpoly ℤ x).natDegree := by
    apply (minpoly.two_le_natDegree_iff hint).mpr
    rintro ⟨z, hz⟩
    change (z : ℝ) = x at hz
    rw [← hz] at hx hx'
    have hz₁ : -1 < z := by exact_mod_cast hx
    have hz₂ : z < 0 := by exact_mod_cast hx'
    omega
  -- The minimal polynomial divides both P and P', so dividing it out
  -- leaves a quotient Q that still vanishes at every distinct real root.
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd hint hp
  have hdiv : P ∣ derivative P * Q := by
    calc
      P = minpoly ℤ x * Q := hQ
      _ ∣ derivative P * Q := mul_dvd_mul_right (minpoly.isIntegrallyClosed_dvd hint hd') Q
  have hdiv' := Polynomial.map_dvd (Int.castRingHom ℝ) hdiv
  rw [Polynomial.map_mul, ← derivative_map] at hdiv'
  have hQ₀ : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hm.ne_zero)
  have hQℝ : Q.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hQ₀
  have hxmem : x ∉ s := fun hxmem => lt_irrefl x (hs x hxmem).1
  have hcard : (insert x s).card ≤ Q.natDegree := by
    refine le_trans (card_le_degree_of_subset_roots (p := Q.map (Int.castRingHom ℝ)) ?_)
      natDegree_map_le
    intro y hy
    apply (mem_roots hQℝ).mpr
    apply isRoot_of_isRoot_of_dvd_derivative_mul (hm.map _).ne_zero hdiv'
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hr
    · exact (hs y hy).2
  rw [Finset.card_insert_of_notMem hxmem] at hcard
  rw [hQ, natDegree_mul (minpoly.ne_zero hint) hQ₀] at hdeg
  omega

end CubeCrossing
