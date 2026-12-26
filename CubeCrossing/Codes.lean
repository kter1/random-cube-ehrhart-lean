import CubeCrossing.Partition

/-! # Integer points in the partition -/

namespace CubeCrossing.Cone
noncomputable section

def Integral {n : ℕ} (x : Space n) : Prop :=
  (∃ k : ℤ, x.1 = k) ∧ ∀ i, ∃ k : ℤ, x.2 i = k

abbrev Shifts (n : ℕ) := Axis n → ℕ

structure Codes {n : ℕ} (B : Finset (Point n)) where
  Atom : Type
  finite : Finite Atom
  deg : Atom → ℕ
  lt : ∀ a, deg a < n
  f : Atom × Shifts n → Space n
  g : Atom × Shifts n → Space n
  inj : Function.Injective f
  revInj : Function.Injective g
  forward : ∀ p, Integral (f p) ∧ Box (f p) ∧ ¬ Good B (f p)
  reverse : ∀ p, Integral (g p) ∧ OpenBox (g p) ∧ g p ∉ interior {y | Good B y}
  cover : ∀ x, Integral x → Box x → ¬ Good B x → ∃ p, f p = x
  ht : ∀ p, (f p).1 = ((deg p.1 + ∑ i, p.2 i : ℕ) : ℝ)
  revHt : ∀ p, (g p).1 = ((n-1-deg p.1 + (∑ i, p.2 i) + 2 : ℕ) : ℝ)

end
end CubeCrossing.Cone
