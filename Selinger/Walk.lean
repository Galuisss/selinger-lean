import Selinger.Collapse

/-! # Directed walks in the algebra of binary polynomials -/

namespace Selinger
open Ctx
universe u
variable {A : Type u} [CA A]

abbrev BinPoly (f : A → A → A) := (closed A).D2 (fun _ => f)
abbrev TriPoly (f : A → A → A → A) := (closed A).D3 (fun _ => f)

theorem code3 {f : A → A → A → A} (h : TriPoly f) :
    ∃ m : A, ∀ x y z, m •ₐ x •ₐ y •ₐ z = f x y z := by
  obtain ⟨u,⟨v,⟨w,_,hw⟩,hv⟩,hu⟩ := h
  exact ⟨w ⟨()⟩, fun x y z => by rw [hw,hv,hu]⟩

/-- Each step replaces y by x in the middle argument of a ternary polynomial. -/
inductive Walk : (A → A → A) → (A → A → A) → Prop
  | nil (f) : Walk f f
  | cons {g} (t : A → A → A → A) (ht : TriPoly t)
      (w : Walk (fun x y => t x x y) g) : Walk (fun x y => t x y y) g

namespace Walk
variable {f g h : A → A → A}

theorem trans (w : Walk f g) (v : Walk g h) : Walk f h := by
  induction w with
  | nil => exact v
  | cons t ht _ ih => exact cons t ht (ih v)

theorem appLeft (w : Walk f g) (p : BinPoly h) :
    Walk (fun x y => f x y •ₐ h x y) (fun x y => g x y •ₐ h x y) := by
  induction w with
  | nil => exact nil _
  | cons t ht _ ih =>
    refine cons (fun x u y => t x u y •ₐ h x y) ?_ ih
    exact D3.mk fun {Δ D _ _ _ _} σ x u y => D.app
      (ht.atSub σ x u y) (p.atSub σ x y)

theorem appRight (w : Walk f g) (p : BinPoly h) :
    Walk (fun x y => h x y •ₐ f x y) (fun x y => h x y •ₐ g x y) := by
  induction w with
  | nil => exact nil _
  | cons t ht _ ih =>
    refine cons (fun x u y => h x y •ₐ t x u y) ?_ ih
    exact D3.mk fun {Δ D _ _ _ _} σ x u y => D.app
      (p.atSub σ x y) (ht.atSub σ x u y)

theorem reverse : Walk (A := A) (fun _ y => y) (fun x _ => x) :=
  cons (fun _ u _ => u) ((closed A).up.up.wk (closed A).up.var) (nil _)

theorem toSequence (w : Walk f g) :
    ∃ (n : Nat) (m : Nat → A) (l : Nat → A → A → A), l 0 = f ∧ l n = g ∧
      (∀ i, i < n → ∀ x y, m i •ₐ x •ₐ y •ₐ y = l i x y) ∧
      (∀ i, i < n → ∀ x y, m i •ₐ x •ₐ x •ₐ y = l (i+1) x y) := by
  induction w with
  | nil f => exact ⟨0,fun _ => CA.k,fun _ => f,rfl,rfl,by simp⟩
  | cons t ht _ ih =>
    obtain ⟨n,m,l,e,b,lo,hi⟩ := ih
    obtain ⟨a,ha⟩ := code3 ht
    refine ⟨n+1,(fun i => Nat.casesOn i a m),(fun i => Nat.casesOn i (fun x y => t x y y) l),
      rfl,b,?_,?_⟩
    · rintro (_|i) h
      · exact fun x y => ha x y y
      · exact lo i (by omega)
    · rintro (_|i) h
      · change ∀ x y, a •ₐ x •ₐ x •ₐ y = l 0 x y
        rw [e]; exact fun x y => ha x x y
      · exact hi i (by omega)

theorem collapse (w : Walk (A := A) (fun x _ => x) (fun _ y => y)) : Subsingleton A := by
  obtain ⟨n,m,l,a,b,lo,hi⟩ := w.toSequence
  exact Chain.collapse (n := n) ⟨m,l,by rw [a]; simp,by rw [b]; simp,lo,hi⟩

end Walk
end Selinger
