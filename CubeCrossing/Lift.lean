import CubeCrossing.Coverage
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Positivity

/-! # Homogeneous coordinates for the cube -/

namespace CubeCrossing.Cone
noncomputable section

abbrev Space (n : ℕ) := ℝ × Point n
abbrev Vertex (n : ℕ) := {v : Point n // Binary v}

instance vertexFinite (n : ℕ) : Fintype (Vertex n) := by
  classical
  have h : {v : Point n | Binary v}.Finite := by
    refine (Set.Finite.pi' (t := fun _ : Fin n => ({0,1} : Set ℝ))
      (fun _ => by simp)).subset ?_
    intro v hv i
    exact hv i
  exact h.fintype

variable {n : ℕ}

def ray (v : Vertex n) : Space n := (1,v.val)
def lift (n : ℕ) : (Vertex n → ℝ) →ₗ[ℝ] Space n where
  toFun a := ∑ v, a v • ray v
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' t a := by simp [Finset.smul_sum, mul_smul]

theorem height (a : Vertex n → ℝ) : (lift n a).1 = ∑ v, a v := by
  simp [lift, ray, Prod.fst_sum]

theorem coord (a : Vertex n → ℝ) (i : Fin n) :
    (lift n a).2 i = ∑ v, a v * v.val i := by
  simp [lift, ray, Prod.snd_sum, Finset.sum_apply]

def cost (B : Finset (Point n)) : (Vertex n → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ v, if v.val ∈ B then 0 else a v
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by split <;> simp)
  map_smul' t a := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun v _ => by split <;> simp)

def Box (x : Space n) : Prop := 0 ≤ x.1 ∧ ∀ i, 0 ≤ x.2 i ∧ x.2 i ≤ x.1

def Good (B : Finset (Point n)) (x : Space n) : Prop :=
  ∃ a, 0 ≤ a ∧ lift n a = x ∧ cost B a = 0

end
end CubeCrossing.Cone
