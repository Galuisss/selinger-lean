import Selinger.Basic

/-! # Generalized Mal’cev operators in a combinatory algebra -/

namespace Selinger

universe u
variable {A : Type u} [CA A] {n : Nat}

/-- Zero-based numbering: m i goes from l i to l (i+1). -/
structure Chain (A : Type u) [CA A] (n : Nat) where
  m : Nat → A
  l : Nat → A → A → A
  start : ∀ x y, l 0 x y = x
  finish : ∀ x y, l n x y = y
  low : ∀ i, i < n → ∀ x y, m i •ₐ x •ₐ y •ₐ y = l i x y
  high : ∀ i, i < n → ∀ x y, m i •ₐ x •ₐ x •ₐ y = l (i+1) x y

namespace Chain
variable (h : Chain A n) {i : Nat}

theorem idem (hi : i ≤ n) (x : A) : h.l i x x = x := by
  induction i with
  | zero => exact h.start x x
  | succ i ih => rw [← h.high i hi, h.low i hi, ih (by omega)]

end Chain
end Selinger
