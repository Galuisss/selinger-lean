import Init

/-!
# Combinatory algebras and parameterized polynomials

A context describes a class of A-valued functions on an arbitrary set of parameters.
Adding a variable uses bracket abstraction. No equality of codes is inferred from
pointwise equality in this file.
-/

namespace Selinger

universe u

class CA (A : Type u) where
  ap : A → A → A
  k : A
  s : A
  k_eq : ∀ x y, ap (ap k x) y = x
  s_eq : ∀ x y z, ap (ap (ap s x) y) z = ap (ap x z) (ap y z)

infixl:70 " •ₐ " => CA.ap

open CA
variable {A : Type u} [CA A]
attribute [simp] CA.k_eq CA.s_eq

def ident : A := s •ₐ k •ₐ k

@[simp] theorem ident_eq (x : A) : (ident : A) •ₐ x = x := by simp [ident]

/-- Admissible families are closed under application and contain constants. -/
structure Ctx (A : Type u) [CA A] (Γ : Type u) where
  mem : (Γ → A) → Prop
  const : ∀ x, mem (fun _ => x)
  app : ∀ {f g}, mem f → mem g → mem (fun i => f i •ₐ g i)

namespace Ctx

variable {Γ Δ Θ : Type u} (C : Ctx A Γ) (D : Ctx A Δ)

/-- Freely add one argument to a parameter family. -/
def up : Ctx A (Γ × A) where
  mem f := ∃ t : Γ → A, C.mem t ∧ ∀ i x, t i •ₐ x = f (i,x)
  const a := ⟨_, C.const (k •ₐ a), by simp⟩
  app := by
    rintro f g ⟨t,ht,et⟩ ⟨v,hv,ev⟩
    exact ⟨_, C.app (C.app (C.const s) ht) hv, by simp [et,ev]⟩

theorem var : C.up.mem (fun i => i.2) :=
  ⟨_, C.const ident, by simp⟩

theorem wk {f : Γ → A} (h : C.mem f) : C.up.mem (fun i => f i.1) :=
  ⟨_, C.app (C.const k) h, by simp⟩

def Sub (σ : Δ → Γ) := ∀ ⦃f⦄, C.mem f → D.mem (fun i => f (σ i))

theorem refl : C.Sub C id := fun _ h => h
theorem fst : C.Sub C.up Prod.fst := fun _ h => C.wk h

variable {C D} {E : Ctx A Θ}

theorem Sub.comp {σ : Δ → Γ} {τ : Θ → Δ} (h : C.Sub D σ) (g : D.Sub E τ) :
    C.Sub E (fun i => σ (τ i)) := fun _ q => g (h q)

theorem Sub.pair {σ : Δ → Γ} {v : Δ → A} (h : C.Sub D σ) (g : D.mem v) :
    C.up.Sub D (fun i => (σ i,v i)) := by
  rintro f ⟨t,ht,et⟩
  simpa only [et] using D.app (h ht) g

variable (C)

def D1 (f : Γ → A → A) := C.up.mem (fun i => f i.1 i.2)
def D2 (f : Γ → A → A → A) := C.up.D1 (fun i y => f i.1 i.2 y)
def D3 (f : Γ → A → A → A → A) := C.up.D2 (fun i y z => f i.1 i.2 y z)

variable {C} {σ : Δ → Γ} {a b c : Δ → A}

theorem D1.atSub {f : Γ → A → A} (hf : C.D1 f) (h : C.Sub D σ) (ha : D.mem a) :
    D.mem (fun i => f (σ i) (a i)) :=
  h.pair ha (f := fun i => f i.1 i.2) hf

theorem D2.atSub {f : Γ → A → A → A} (hf : C.D2 f) (h : C.Sub D σ)
    (ha : D.mem a) (hb : D.mem b) : D.mem (fun i => f (σ i) (a i) (b i)) :=
  D1.atSub hf (h.pair ha) hb

theorem D3.atSub {f : Γ → A → A → A → A} (hf : C.D3 f) (h : C.Sub D σ)
    (ha : D.mem a) (hb : D.mem b) (hc : D.mem c) :
    D.mem (fun i => f (σ i) (a i) (b i) (c i)) :=
  D2.atSub hf (h.pair ha) hb hc

theorem D1.mk {f : Γ → A → A}
    (h : ∀ {Δ : Type u} {D : Ctx A Δ} {σ : Δ → Γ} {a : Δ → A},
      C.Sub D σ → D.mem a → D.mem (fun i => f (σ i) (a i))) : C.D1 f :=
  h C.fst C.var

theorem D2.mk {f : Γ → A → A → A}
    (h : ∀ {Δ : Type u} {D : Ctx A Δ} {σ : Δ → Γ} {a b : Δ → A},
      C.Sub D σ → D.mem a → D.mem b → D.mem (fun i => f (σ i) (a i) (b i))) : C.D2 f :=
  D1.mk fun s a => h (C.fst.comp s) (s C.var) a

theorem D3.mk {f : Γ → A → A → A → A}
    (h : ∀ {Δ : Type u} {D : Ctx A Δ} {σ : Δ → Γ} {a b c : Δ → A},
      C.Sub D σ → D.mem a → D.mem b → D.mem c →
      D.mem (fun i => f (σ i) (a i) (b i) (c i))) : C.D3 f :=
  D2.mk fun s b c => h (C.fst.comp s) (s C.var) b c

/-- A fixed point, uniform in all parameters. -/
theorem fix {f : Γ → A → A} (h : C.D1 f) :
    ∃ x, C.mem x ∧ ∀ i, x i = f i (x i) := by
  have hd : C.D1 (fun i y => f i (y •ₐ y)) :=
    h.atSub C.fst (C.up.app C.var C.var)
  obtain ⟨t,ht,et⟩ := hd
  exact ⟨_, C.app ht ht, fun i => et i (t i)⟩

/-- A pair of simultaneous fixed points, by nesting. -/
theorem fixTwo {p q : Γ → A → A → A} (hp : C.D2 p) (hq : C.D2 q) :
    ∃ x y, C.mem x ∧ C.mem y ∧ (∀ i, x i = p i (x i) (y i)) ∧
      (∀ i, y i = q i (x i) (y i)) := by
  obtain ⟨r,hr,er⟩ := fix (C := C.up) (f := fun i y => q i.1 i.2 y) hq
  obtain ⟨x,hx,ex⟩ := fix (C := C) (f := fun i x => p i x (r (i,x)))
    (hp.atSub C.fst C.var hr)
  exact ⟨x, _, hx, C.refl.pair hx hr, ex, fun i => er (i,x i)⟩

def closed (A : Type u) [CA A] : Ctx A (ULift.{u} Unit) where
  mem _ := True
  const _ := trivial
  app := fun _ _ => trivial

end Ctx
end Selinger
