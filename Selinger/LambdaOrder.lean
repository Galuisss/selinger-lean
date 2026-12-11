import Selinger.Extension

/-! # Ordering abstraction by means of fresh variables -/

namespace Selinger
open CA (k s)
open Term
universe u v
variable {A : Type u} [CA A] {P : Type v}

def one : A := s •ₐ (k •ₐ ident)

@[simp] theorem one_apply (a x : A) : (one : A) •ₐ a •ₐ x = a •ₐ x := by simp [one]

def MeyerScott (A : Type u) [CA A] : Prop :=
  ∀ a b : A, (∀ x : A, a •ₐ x = b •ₐ x) → one •ₐ a = one •ₐ b

def Extensional (A : Type u) [CA A] : Prop :=
  ∀ a b : A, (∀ x : A, a •ₐ x = b •ₐ x) → a = b

def LambdaOrder (A : Type u) [CA A] [LE A] : Prop :=
  ∀ a b : A, (∀ x : A, a •ₐ x ≤ b •ₐ x) → one •ₐ a ≤ one •ₐ b

theorem LambdaOrder.ms [LE A] [Std.IsPartialOrder A] (h : LambdaOrder A) : MeyerScott A :=
  fun a b eq => Std.le_antisymm (h a b fun x => by rw [eq x]; exact Std.le_refl _)
    (h b a fun x => by rw [eq x]; exact Std.le_refl _)

namespace Poly

def put (ρ : P ⊕ Nat → A) (j : Nat) (a : A) : P ⊕ Nat → A
  | .inl p => ρ (.inl p)
  | .inr i => if i = j then a else ρ (.inr i)

/-- Bracket abstraction, normalized at each node. -/
def raw (j : Nat) : Poly A P → Poly A P
  | val a => ap (val k) (val a)
  | var (.inl p) => ap (val k) (coord p)
  | var (.inr i) => if i = j then val ident else ap (val k) (var (.inr i))
  | ap f g => ap (ap (val s) (ap (val one) (raw j f))) (ap (val one) (raw j g))

def abs (j : Nat) (t : Poly A P) := ap (val one) (raw j t)

theorem raw_apply (ρ : P ⊕ Nat → A) (j : Nat) (a : A) (t : Poly A P) :
    eval id ρ (raw j t) •ₐ a = eval id (put ρ j a) t := by
  induction t with
  | val => simp [raw,eval]
  | var v =>
    cases v with
    | inl => simp [raw,coord,eval,put]
    | inr i => by_cases e : i = j <;> simp [raw,eval,put,e]
  | ap f g l r => simp [raw,eval,l,r]

theorem Below.abs [LE P] (h : MeyerScott A) {f g : Poly A P} (e : Below f g) (j : Nat) :
    Below (Poly.abs j f) (Poly.abs j g) := by
  induction e with
  | same he =>
    refine .same fun ρ => h _ _ fun a => ?_
    change eval id ρ (raw j _) •ₐ a = eval id ρ (raw j _) •ₐ a
    rw [raw_apply,raw_apply,he]
  | edge hp => exact .app (.refl _) (.app (.refl _) (.edge hp))
  | app _ _ l r => exact .app (.refl _) (.app (.app (.refl _) l) r)
  | trans _ _ l r => exact .trans l r

def bound : Poly A P → Nat
  | val _ | var (.inl _) => 0
  | var (.inr i) => i+1
  | ap t u => max (bound t) (bound u)

theorem fresh (ρ : P ⊕ Nat → A) (j : Nat) (a : A) (t : Poly A P) (hj : bound t ≤ j) :
    eval id (put ρ j a) t = eval id ρ t := by
  induction t with
  | val => rfl
  | var v =>
    cases v with
    | inl => rfl
    | inr i =>
      simp only [bound] at hj
      simp [eval,put,show i ≠ j by omega]
  | ap f g l r =>
    simp only [bound] at hj
    rw [eval,eval,l (by omega),r (by omega)]

end Poly

namespace Ext
open Poly
variable [LE P]

theorem old_one : old P (one : A) = one := by
  simp only [one,ident,old_app,old_k,old_s]

theorem abs_fresh (h : MeyerScott A) (t : Poly A P) (j : Nat) (hj : bound t ≤ j) :
    mk (Poly.abs j (ap t (var (.inr j)))) = one •ₐ mk t := by
  rw [← old_one]
  refine equal (q := ap (val one) t) ?_
  intro ρ
  simp only [Poly.abs,eval,id_eq]
  apply h
  intro u
  rw [raw_apply,eval,fresh ρ j u t hj]
  simp [eval,put]

theorem lambdaOrder (h : MeyerScott A) : LambdaOrder (Ext A P) := by
  intro x y e
  obtain ⟨f,rfl⟩ := rep x
  obtain ⟨g,rfl⟩ := rep y
  let j := max (bound f) (bound g)
  have t : Below (ap f (var (.inr j))) (ap g (var (.inr j))) := e (mk (var (.inr j)))
  rw [← abs_fresh h f j (Nat.le_max_left _ _), ← abs_fresh h g j (Nat.le_max_right _ _)]
  exact t.abs h j

theorem one_ext (h : Extensional A) (x : Ext A P) : one •ₐ x = x := by
  obtain ⟨f,rfl⟩ := rep x
  rw [← old_one]
  exact equal (p := ap (val one) f) (q := f) fun ρ => h _ _ fun a => by simp [eval]

theorem pointwise (h : Extensional A) (x y : Ext A P) :
    x ≤ y ↔ ∀ z, x •ₐ z ≤ y •ₐ z := by
  have ms : MeyerScott A := fun a b e => congrArg (fun t => one •ₐ t) (h a b e)
  exact ⟨fun g z => mono g (Std.le_refl z), fun g => by
    simpa only [one_ext h] using lambdaOrder ms x y g⟩

theorem extensional (h : Extensional A) : Extensional (Ext A P) := by
  intro x y g
  exact Std.le_antisymm ((pointwise h x y).mpr fun z => by rw [g]; exact Std.le_refl _)
    ((pointwise h y x).mpr fun z => by rw [g]; exact Std.le_refl _)

end Ext
end Selinger
