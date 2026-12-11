import Selinger.Basic

/-!
# Composition and split arguments

Codes are elements of the algebra. The two conclusions of `Shift` distinguish
an equality at one particular input from an equality of codes.
-/

namespace Selinger
open CA Ctx
universe u
variable {A : Type u} [CA A] {Γ : Type u} {C : Ctx A Γ}

def cp (f g : A) : A := s •ₐ (k •ₐ f) •ₐ g

@[simp] theorem cp_eval (f g x : A) : cp f g •ₐ x = f •ₐ (g •ₐ x) := by simp [cp]

theorem Ctx.cp {f g : Γ → A} (C : Ctx A Γ) (hf : C.mem f) (hg : C.mem g) :
    C.mem (fun i => Selinger.cp (f i) (g i)) :=
  C.app (C.app (C.const s) (C.app (C.const k) hf)) hg

def front (m p q : A) : A := s •ₐ (s •ₐ m •ₐ (k •ₐ p)) •ₐ (k •ₐ q)

@[simp] theorem front_eval (m p q x : A) :
    front m p q •ₐ x = m •ₐ x •ₐ p •ₐ q := by simp [front]

theorem Ctx.front {p q : Γ → A} (C : Ctx A Γ) (m : A) (hp : C.mem p) (hq : C.mem q) :
    C.mem (fun i => Selinger.front m (p i) (q i)) :=
  C.app (C.app (C.const s) (C.app (C.const (s •ₐ m)) (C.app (C.const k) hp)))
    (C.app (C.const k) hq)

/-- A single fixed-point combinator. -/
theorem existsY (A : Type u) [CA A] : ∃ Y : A, ∀ g, Y •ₐ g = g •ₐ (Y •ₐ g) := by
  let D := (closed A).up
  obtain ⟨f, hf, ef⟩ := Ctx.fix (C := D) (f := fun i x => i.2 •ₐ x)
    (D.up.app (D.wk (closed A).var) D.var)
  obtain ⟨t, _, et⟩ := hf
  exact ⟨t ⟨()⟩, fun g => by rw [et]; exact ef (_,g)⟩

def Unary (f : A → A) : Prop :=
  ∀ {Γ : Type u} {C : Ctx A Γ} {x : Γ → A}, C.mem x → C.mem (fun i => f (x i))

def Binary (f : A → A → A) : Prop :=
  ∀ {Γ : Type u} {C : Ctx A Γ} {x y : Γ → A},
    C.mem x → C.mem y → C.mem (fun i => f (x i) (y i))

def twice (l : A → A) (x : A) : A := cp (l x) (l x)

structure Anchor (l : A → A) : Prop where
  poly : Unary l
  at_self : ∀ x, l x •ₐ x = x

structure Shift (l v : A → A) where
  adjust : A → A → A
  poly : Binary adjust
  at_self : ∀ x, adjust x x = l x
  at_input : ∀ x z, adjust x z •ₐ z = v x •ₐ z

variable {l v : A → A}

theorem Anchor.twice (h : Anchor l) : Anchor (twice l) := by
  constructor
  · intro Γ C x hx
    exact C.cp (h.poly hx) (h.poly hx)
  · simp [Selinger.twice,h.at_self]

def Shift.twice (g : Shift l v) (hv : Anchor v) : Shift (twice l) (twice v) where
  adjust x z := cp (g.adjust x (v x •ₐ z)) (g.adjust x z)
  poly := by
    intro Γ C x z hx hz
    exact C.cp (g.poly hx (C.app (hv.poly hx) hz)) (g.poly hx hz)
  at_self := by simp [hv.at_self,g.at_self,Selinger.twice]
  at_input := by simp [Selinger.twice,g.at_input]

end Selinger
