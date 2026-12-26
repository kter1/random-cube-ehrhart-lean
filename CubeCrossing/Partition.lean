import CubeCrossing.Lift

/-! # A half-open partition of the missing cone

Each cell has n+1 binary rays, with a choice of open facets.
Reversing all facets gives an injection into the open cube cone outside
the interior of the selected cone.
-/

namespace CubeCrossing.Cone
noncomputable section

abbrev Axis (n : ℕ) := Fin (n+1)

def Side {n : ℕ} (d a : Axis n → ℝ) : Prop :=
  ∀ i, 0 ≤ a i ∧ (a i = 0 → 0 < d i)

def OpenBox {n : ℕ} (x : Space n) : Prop :=
  0 < x.1 ∧ ∀ i, 0 < x.2 i ∧ x.2 i < x.1

structure Partition {n : ℕ} (B : Finset (Point n)) where
  Cell : Type
  T : Cell → (Axis n → ℝ) →ₗ[ℝ] Space n
  dir : Cell → Axis n → ℝ
  rays : ∀ c, ∃ v : Axis n → Vertex n, ∀ a, T c a = ∑ i, a i • ray (v i)
  nz : ∀ c i, dir c i ≠ 0
  cover : ∀ x, Box x → ¬ Good B x → ∃ c a, Side (dir c) a ∧ T c a = x
  forward : ∀ c a, Side (dir c) a → Box (T c a) ∧ ¬ Good B (T c a)
  backward : ∀ c a, Side (-dir c) a →
    OpenBox (T c a) ∧ T c a ∉ interior {y | Good B y}
  unique : ∀ (t : ℝ), t ≠ 0 → ∀ c e a b,
    Side (t • dir c) a → Side (t • dir e) b → T c a = T e b → c = e ∧ a = b

end
end CubeCrossing.Cone
