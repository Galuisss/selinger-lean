import Init

/-!
# Order completeness of the untyped lambda calculus

Lean 4.36.0. The main statements are `Selinger.order_complete` and
`Selinger.closed_order_complete`. See `Selinger.noChain` for the algebraic
theorem and `Selinger.realize` for the version with a prescribed poset.
-/

set_option autoImplicit false

/-! ## Selinger.Syntax -/

section

/-! # Untyped lambda terms with constants and a countable supply of variables -/

namespace Selinger
universe u
variable {C : Type u}

/-- Finite de Bruijn terms, with index 0 bound by the nearest abstraction. -/
inductive Lm (C : Type u) where
  | var (i : Nat)
  | con (c : C)
  | app (f a : Lm C)
  | lam (t : Lm C)

infixl:70 " ⬝ " => Lm.app

def push {X : Type u} (x : X) (ρ : Nat → X) : Nat → X
  | 0 => x
  | i+1 => ρ i

namespace Lm
def liftRen (f : Nat → Nat) := push 0 (fun i => f i + 1)

def ren (f : Nat → Nat) : Lm C → Lm C
  | var i => var (f i)
  | con c => con c
  | app t u => app (ren f t) (ren f u)
  | lam t => lam (ren (liftRen f) t)

def liftSub (σ : Nat → Lm C) := push (var 0) (fun i => ren Nat.succ (σ i))

def sub (σ : Nat → Lm C) : Lm C → Lm C
  | var i => σ i
  | con c => con c
  | app t u => app (sub σ t) (sub σ u)
  | lam t => lam (sub (liftSub σ) t)

def inst (t a : Lm C) := sub (push a var) t

theorem ren_ren (t : Lm C) (f g : Nat → Nat) :
    ren f (ren g t) = ren (fun i => f (g i)) t := by
  induction t generalizing f g with
  | var | con => rfl
  | app t u ht hu => simp only [ren,ht,hu]
  | lam t ih =>
    rw [ren,ren,ren,ih]
    congr 2
    funext i; cases i <;> rfl

theorem sub_ren (t : Lm C) (σ : Nat → Lm C) (f : Nat → Nat) :
    sub σ (ren f t) = sub (fun i => σ (f i)) t := by
  induction t generalizing σ f with
  | var | con => rfl
  | app t u ht hu => simp only [ren,sub,ht,hu]
  | lam t ih =>
    rw [ren,sub,sub,ih]
    congr 2
    funext i; cases i <;> rfl

theorem ren_sub (t : Lm C) (f : Nat → Nat) (σ : Nat → Lm C) :
    ren f (sub σ t) = sub (fun i => ren f (σ i)) t := by
  induction t generalizing σ f with
  | var | con => rfl
  | app t u ht hu => simp only [ren,sub,ht,hu]
  | lam t ih =>
    rw [sub,ren,sub,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [liftSub,push,ren_ren]; rfl

@[simp] theorem sub_var (t : Lm C) : sub var t = t := by
  induction t with
  | var | con => rfl
  | app t u ht hu => simp [sub,ht,hu]
  | lam t ih =>
    have e : liftSub (C := C) var = var := by funext i; cases i <;> rfl
    rw [sub,e,ih]

@[simp] theorem inst_ren (t a : Lm C) : inst (ren Nat.succ t) a = t := by
  rw [inst,sub_ren]
  exact sub_var t

theorem sub_sub (t : Lm C) (σ τ : Nat → Lm C) :
    sub σ (sub τ t) = sub (fun i => sub σ (τ i)) t := by
  induction t generalizing σ τ with
  | var | con => rfl
  | app t u ht hu => simp only [sub,ht,hu]
  | lam t ih =>
    rw [sub,sub,sub,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [liftSub,push,sub_ren,ren_sub]

theorem inst_lift (t a : Lm C) (σ : Nat → Lm C) :
    inst (sub (liftSub σ) t) a = sub (push a σ) t := by
  rw [inst,sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_ren (σ i) a

def bound : Lm C → Nat
  | var i => i+1
  | con _ => 0
  | app t v => max (bound t) (bound v)
  | lam t => bound t - 1

theorem sub_agree (t : Lm C) {σ τ : Nat → Lm C} (e : ∀ i, i < bound t → σ i = τ i) :
    sub σ t = sub τ t := by
  induction t generalizing σ τ with
  | var i => exact e i (by simp [bound])
  | con => rfl
  | app t u ht hu =>
    simp only [bound] at e
    rw [sub,sub,ht (σ := σ) (τ := τ) (by intros; apply e; omega),
      hu (σ := σ) (τ := τ) (by intros; apply e; omega)]
  | lam t ih =>
    simp only [bound] at e
    rw [sub,sub]
    apply congrArg lam
    apply ih
    rintro (_|i) hi
    · rfl
    · exact congrArg (ren Nat.succ) (e i (by omega))

theorem sub_as_ren (t : Lm C) (f : Nat → Nat) :
    sub (fun i => var (f i)) t = ren f t := by
  rw [← sub_ren t var f, sub_var]

end Lm

open Lm
/-- A lambda theory is a congruence containing beta. Alpha is built into
    de Bruijn syntax. No eta or omega rule is required. -/
structure Theory (C : Type u) where
  eq : Lm C → Lm C → Prop
  equiv : Equivalence eq
  app : ∀ {t u a b}, eq t u → eq a b → eq (t ⬝ a) (u ⬝ b)
  lam : ∀ {t u}, eq t u → eq (Lm.lam t) (Lm.lam u)
  beta : ∀ t a, eq (Lm.lam t ⬝ a) (inst t a)

namespace Theory

variable (T : Theory C) {t u : Lm C}

def Consistent := ∃ t u, ¬ T.eq t u

theorem inst_congr (h : T.eq t u) (a : Lm C) : T.eq (inst t a) (inst u a) :=
  T.equiv.trans (T.equiv.symm (T.beta t a))
    (T.equiv.trans (T.app (T.lam h) (T.equiv.refl a)) (T.beta u a))

def env (n : Nat) (σ : Nat → Lm C) (i : Nat) : Lm C :=
  if i < n then σ i else var (i-n)

theorem env_succ (n : Nat) (σ : Nat → Lm C) (t : Lm C) :
    sub (env (n+1) σ) t =
    sub (env n (fun j => σ (j+1))) (inst t (ren (fun i => i+n) (σ 0))) := by
  rw [inst,sub_sub]
  congr 1
  funext i
  cases i with
  | zero =>
    simp only [push,sub_ren]
    have e : (fun i => env n (fun j => σ (j+1)) (i+n)) = var := by funext i; simp [env,show ¬ i+n < n by omega]
    rw [e,sub_var]
    simp [env]
  | succ i => simp [push,sub,env]

theorem sub_congr (h : T.eq t u) (σ : Nat → Lm C) : T.eq (sub σ t) (sub σ u) := by
  have aux (n : Nat) (σ : Nat → Lm C) {p q : Lm C} (hp : T.eq p q) :
      T.eq (sub (env n σ) p) (sub (env n σ) q) := by
    induction n generalizing σ p q with
    | zero =>
      have e : env 0 σ = var := by funext i; simp [env]
      rwa [e,sub_var,sub_var]
    | succ n ih =>
      rw [env_succ,env_succ]
      exact ih _ (T.inst_congr hp _)
  let n := max t.bound u.bound
  rw [sub_agree t (τ := env n σ) (by intro i e; simp [env,show i < n by unfold n; omega]),
      sub_agree u (τ := env n σ) (by intro i e; simp [env,show i < n by unfold n; omega])]
  exact aux n σ h

end Theory
end Selinger

end

/-! ## Selinger.Basic -/

section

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

end

/-! ## Selinger.HM -/

section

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

end

/-! ## Selinger.Codes -/

section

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

end

/-! ## Selinger.Selectors -/

section

/-! # Uniform synchronization of two fixed-point selectors -/

namespace Selinger
open Ctx
universe u
variable {A : Type u} [CA A] {Γ Δ : Type u} {C : Ctx A Γ} {D : Ctx A Δ}

structure Picks (C : Ctx A Γ) (F S P : Γ → A → A) : Prop where
  poly : C.D1 P
  eqn : ∀ g t, P g t = F g (t •ₐ S g (P g t))

def Sync (l r : A → A) : Prop :=
  ∀ {Γ : Type u} {C : Ctx A Γ} {F S P Q : Γ → A → A},
    C.D1 S → Picks C F S P → Picks C F S Q →
    ∃ x, C.mem x ∧ (∀ g, x g = P g (l (S g (x g)))) ∧
      (∀ g, x g = Q g (r (S g (x g))))

variable {F S P Q : Γ → A → A} {l r u v : A → A}

theorem Picks.sub {σ : Δ → Γ} (p : Picks C F S P) (h : C.Sub D σ) :
    Picks D (fun g => F (σ g)) (fun g => S (σ g)) (fun g => P (σ g)) :=
  ⟨D1.mk fun τ t => p.poly.atSub (h.comp τ) t, fun g => p.eqn (σ g)⟩

/-- Solve a family of equations with one free argument besides the parameters. -/
theorem feedback {T : Γ → A → A → A} (h : C.D2 T) :
    ∃ L, C.D1 L ∧ ∀ g t, L g t = T g t (L g t) := by
  obtain ⟨f,hf,ef⟩ := Ctx.fix (C := C.up) (f := fun i w => T i.1 i.2 w) h
  exact ⟨fun g t => f (g,t),hf,fun g t => ef (g,t)⟩

/-- Alter the postcomposition only at the selected input. -/
theorem leftPick (a : Shift l v) {b : Γ → A} (hb : C.mem b)
    (hs : C.D1 S) (p : Picks C F S P) :
    ∃ L, Picks C (fun g z => F g (v (b g) •ₐ z)) S L ∧
      ∀ g t, L g t = P g (cp (a.adjust (b g) (t •ₐ S g (L g t))) t) := by
  let T := fun g t w => P g (cp (a.adjust (b g) (t •ₐ S g w)) t)
  have ht : C.D2 T := by
    apply D2.mk
    intro Δ D σ t w h xt xw
    exact p.poly.atSub h (D.cp (a.poly (h hb) (D.app xt (hs.atSub h xw))) xt)
  obtain ⟨L,hL,e⟩ := feedback ht
  refine ⟨L,⟨hL,?_⟩,e⟩
  intro g t
  have eq := e g t
  unfold T at eq
  exact eq.trans (by rw [p.eqn, ← eq, cp_eval, a.at_input])

/-- Alter the precomposition only at the selected input. -/
theorem rightPick (a : Shift r u) {x : Γ → A} (hx : C.mem x)
    (hs : C.D1 S) (q : Picks C F S Q) :
    ∃ R, Picks C F (fun g z => u (x g) •ₐ S g z) R ∧
      ∀ g t, R g t = Q g (cp t (a.adjust (x g) (S g (R g t)))) := by
  let T := fun g t w => Q g (cp t (a.adjust (x g) (S g w)))
  have ht : C.D2 T := by
    apply D2.mk
    intro Δ D σ t w h xt xw
    exact q.poly.atSub h (D.cp xt (a.poly (h hx) (hs.atSub h xw)))
  obtain ⟨R,hR,e⟩ := feedback ht
  refine ⟨R,⟨hR,?_⟩,e⟩
  intro g t
  have eq := e g t
  unfold T at eq
  exact eq.trans (by rw [q.eqn, ← eq, cp_eval, a.at_input])

theorem Picks.post (p : Picks C F S P) {t : Γ → A} (ht : C.mem t) :
    Picks C (fun g z => F g (t g •ₐ z)) S (fun g c => P g (cp (t g) c)) := by
  constructor
  · exact D1.mk fun {Δ D _ _} σ c => p.poly.atSub σ (D.cp (σ ht) c)
  · intro g c
    exact (p.eqn g _).trans (by rw [cp_eval])

theorem Picks.pre (p : Picks C F S P) {t : Γ → A} (ht : C.mem t) :
    Picks C F (fun g z => t g •ₐ S g z) (fun g c => P g (cp c (t g))) := by
  constructor
  · exact D1.mk fun {Δ D _ _} σ c => p.poly.atSub σ (D.cp c (σ ht))
  · intro g c
    exact (p.eqn g _).trans (by rw [cp_eval])

/-- Join two overlapping intervals. After the two recursive calls the
    two inner equations have exactly the same code as argument to P. -/
theorem Sync.join (hu : Anchor u) (hv : Anchor v) (hl : Anchor l)
    (a : Shift l v) (b : Shift r u)
    (left : Sync l u) (right : Sync v r) :
    Sync (twice l) (twice r) := by
  intro Γ C F S P Q hs p q
  let D := C.up.up
  let π : (Γ × A) × A → Γ := fun g => g.1.1
  have hπ : C.Sub D π := C.fst.comp C.up.fst
  let x : (Γ × A) × A → A := fun g => S (π g) g.1.2
  let z : (Γ × A) × A → A := fun g => u (x g) •ₐ S (π g) g.2
  have hx : D.mem x := hs.atSub hπ (C.up.wk C.var)
  have hz : D.mem z := D.app (hu.poly hx) (hs.atSub hπ C.up.var)
  have hs' : D.D1 (fun g => S (π g)) :=
    D1.mk fun σ t => hs.atSub (hπ.comp σ) t
  have ht : D.D1 (fun g w => u (x g) •ₐ S (π g) w) :=
    D1.mk fun {Δ E _ _} σ t => E.app (σ (hu.poly hx)) (hs'.atSub σ t)
  have p' := p.sub hπ
  obtain ⟨L,hL,eL⟩ := leftPick a hz hs' p'
  obtain ⟨R,hR,eR⟩ := rightPick b hx hs' (q.sub hπ)
  obtain ⟨X,hX,ex,ex'⟩ := left hs' hL (p'.post (hv.poly hz))
  obtain ⟨Y,hY,ey',ey⟩ := right ht (p'.pre (hu.poly hx)) hR
  obtain ⟨c,d,hc,_,ec,ed⟩ := Ctx.fixTwo (C := C)
    (p := fun g i j => X ((g,i),j)) (q := fun g i j => Y ((g,i),j)) hX hY
  refine ⟨c,hc,?_⟩
  have both (g : Γ) :
      c g = P g (twice l (S g (c g))) ∧ c g = Q g (twice r (S g (c g))) := by
    let w := ((g,c g),d g)
    have exw : X w = c g := (ec g).symm
    have eyw : Y w = d g := (ed g).symm
    have hmid : c g = d g := by
      have e := ex' w
      have f := ey' w
      rw [exw] at e
      rw [eyw] at f
      exact e.trans f.symm
    have ez : z w = S g (c g) := by
      change u (S g (c g)) •ₐ S g (d g) = _
      rw [← hmid,hu.at_self]
    constructor
    · have e := ex w
      rw [exw] at e
      refine e.trans ((eL w _).trans ?_)
      rw [← e, ez]
      change P g (cp (a.adjust (S g (c g)) (l (S g (c g)) •ₐ S g (c g))) _) = _
      rw [hl.at_self,a.at_self]
      rfl
    · have e := ey w
      rw [eyw,← hmid] at e
      change c g = R w (r (u (S g (c g)) •ₐ S g (c g))) at e
      rw [hu.at_self] at e
      refine e.trans ((eR w _).trans ?_)
      rw [← e]
      change Q g (cp _ (b.adjust (S g (c g)) (S g (c g)))) = _
      rw [b.at_self]
      rfl
  exact ⟨fun g => (both g).1,fun g => (both g).2⟩

end Selinger

end

/-! ## Selinger.Merge -/

section

/-! # Interval induction on a chain of ternary combinators -/

namespace Selinger
open Ctx
universe u
variable {A : Type u} [CA A] {l r : A → A}

def power : Nat → (A → A) → A → A
  | 0,f => f
  | d+1,f => twice (power d f)

theorem Anchor.power (p : Anchor l) (d : Nat) : Anchor (power d l) := by
  induction d with
  | zero => exact p
  | succ _ ih => exact ih.twice

def Shift.power (p : Shift l r) (h : Anchor r) : (d : Nat) → Shift (power d l) (power d r)
  | 0 => p
  | d+1 => (power p h d).twice (h.power d)

theorem power_id {f : A → A} (h : ∀ p x, f p •ₐ x = x) (d : Nat) (p x : A) :
    power d f p •ₐ x = x := by
  induction d generalizing x with
  | zero => exact h p x
  | succ d ih => simp only [power,twice,cp_eval,ih]

namespace Chain
variable {n : Nat} (h : Chain A n) {i : Nat}

def L (i : Nat) (p : A) : A := front (h.m i) p p
def R (i : Nat) (p : A) : A := h.m i •ₐ p •ₐ p

theorem L_apply (hi : i < n) (p x : A) : h.L i p •ₐ x = h.l i x p := by
  rw [L,front_eval,h.low i hi]

theorem R_apply (hi : i < n) (p x : A) : h.R i p •ₐ x = h.l (i+1) p x :=
  h.high i hi p x

theorem L_anchor (hi : i < n) : Anchor (h.L i) where
  poly := by
    intro Γ C x hx
    exact C.front _ hx hx
  at_self x := (h.L_apply hi x x).trans (h.idem (Nat.le_of_lt hi) x)

theorem R_anchor (hi : i < n) : Anchor (h.R i) where
  poly := by
    intro Γ C x hx
    exact C.app (C.app (C.const _) hx) hx
  at_self x := (h.R_apply hi x x).trans (h.idem hi x)

def L_shift (hi : i+1 < n) : Shift (h.L i) (h.L (i+1)) where
  adjust b q := front (h.m i) q b
  poly := by
    intro Γ C x y hx hy
    exact C.front _ hy hx
  at_self _ := rfl
  at_input x z := by rw [front_eval,h.high i (by omega),h.L_apply hi]

def R_shift (hi : i+1 < n) : Shift (h.R (i+1)) (h.R i) where
  adjust x w := h.m (i+1) •ₐ x •ₐ w
  poly := by
    intro Γ C x y hx hy
    exact C.app (C.app (C.const _) hx) hy
  at_self _ := rfl
  at_input x z := by rw [h.low (i+1) hi, h.R_apply (i := i) (by omega)]

/-- Both selector equations expand at the triple (S x, S x, S y). -/
theorem single (i : Nat) : Sync (h.L i) (h.R i) := by
  intro Γ C F S P Q hs hp hq
  let T := fun g a b => front (h.m i) (S g a) (S g b)
  let W := fun g a => h.m i •ₐ S g a •ₐ S g a
  have pt : C.D2 (fun g a b => P g (T g a b)) := by
    apply D2.mk
    intro Δ D σ a b τ ha hb
    exact hp.poly.atSub τ (D.front _ (hs.atSub τ ha) (hs.atSub τ hb))
  have qw : C.D2 (fun g a _ => Q g (W g a)) := by
    apply D2.mk
    intro Δ D σ a b τ ha _
    exact hq.poly.atSub τ (D.app (D.app (D.const _) (hs.atSub τ ha)) (hs.atSub τ ha))
  obtain ⟨x,y,hx,_,ex,ey⟩ := fixTwo pt qw
  have eq (g : Γ) : x g = y g := by
    have a : x g = F g (T g (x g) (y g) •ₐ S g (x g)) :=
      (ex g).trans ((hp.eqn g _).trans (by rw [← ex g]))
    have b : y g = F g (W g (x g) •ₐ S g (y g)) :=
      (ey g).trans ((hq.eqn g _).trans (by rw [← ey g]))
    exact a.trans (by rw [show T g (x g) (y g) •ₐ S g (x g) = W g (x g) •ₐ S g (y g)
      from front_eval _ _ _ _]; exact b.symm)
  exact ⟨x,hx,fun g => by simpa only [← eq g,T,L] using ex g,fun g => (eq g).trans (ey g)⟩

theorem interval (d i : Nat) (hi : i+d < n) :
    Sync (power d (h.L i)) (power d (h.R (i+d))) := by
  induction d generalizing i with
  | zero => exact h.single i
  | succ d ih =>
    have a : i+1 < n := by omega
    have b : i+d < n := by omega
    have left : Sync (power d (h.L i)) (power d (h.R (i+d))) := ih i b
    have right : Sync (power d (h.L (i+1))) (power d (h.R (i+1+d))) := ih (i+1) (by omega)
    rw [show i+1+d = i+d+1 by omega] at right
    intro Γ C F S P Q hs p q
    exact Sync.join ((h.R_anchor b).power d) ((h.L_anchor a).power d)
      ((h.L_anchor (i := i) (by omega)).power d)
      ((h.L_shift a).power (h.L_anchor a) d)
      ((h.R_shift (i := i+d) hi).power (h.R_anchor b) d)
      left right hs p q

end Chain
end Selinger

end

/-! ## Selinger.Collapse -/

section

/-! # No nontrivial combinatory algebra admits a finite chain -/

namespace Selinger
open Ctx
universe u
variable {A : Type u} [CA A] {n : Nat}

def Picker (F P : A → A) :=
  (closed A).D1 (fun _ => P) ∧ ∀ t, P t = F (t •ₐ P t)

theorem Sync.use {l r F P Q : A → A} (sync : Sync l r)
    (p : Picker F P) (q : Picker F Q) :
    ∃ x, x = P (l x) ∧ x = Q (r x) := by
  have hp : Picks (closed A) (fun _ => F) (fun _ x => x) (fun _ => P) :=
    ⟨p.1, fun _ => p.2⟩
  have hq : Picks (closed A) (fun _ => F) (fun _ x => x) (fun _ => Q) :=
    ⟨q.1, fun _ => q.2⟩
  obtain ⟨x,_,e,f⟩ := sync (C := closed A) (S := fun _ x => x) (closed A).var hp hq
  exact ⟨_,e ⟨()⟩,f ⟨()⟩⟩

namespace Chain

variable (h : Chain A n) {l r : A → A}
variable (sync : Sync l r) (hl : ∀ a x, l a •ₐ x = x) (hr : ∀ a x, r a •ₐ x = x)
variable {Y : A} (hy : ∀ g, Y •ₐ g = g •ₐ (Y •ₐ g))

include h sync hl hr hy in
/-- Each successful step transmits the chosen value for every possible
    left code. No extensional comparison of fixed points is used. -/
theorem transmit (a : A) (i : Nat) (hi : i ≤ n) :
    ∃ P, Picker (h.l i a) P ∧ ∀ z, P (l z) = a := by
  induction i with
  | zero =>
    exact ⟨fun _ => a, ⟨(closed A).up.const a,fun _ => (h.start a _).symm⟩,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨P,hP,hPa⟩ := ih (by omega)
    let V := fun c t u => Y •ₐ cp (h.m i •ₐ a •ₐ c) (cp t u)
    let D := (closed A).up
    let P' := fun t => V a t (r a)
    refine ⟨P',⟨?_,?_⟩,?_⟩
    · exact D.app (D.const Y) (D.cp (D.const _) (D.cp (closed A).var (D.const _)))
    · intro t
      change Y •ₐ _ = _
      rw [hy, cp_eval, cp_eval, hr, h.high i hi]
    · intro z
      let T := fun (_ : ULift.{u} Unit) (t w : A) => V (t •ₐ w) (l z) t
      have ht : (closed A).D2 T := by
        apply D2.mk
        intro Γ C σ t w _ h₁ h₂
        exact C.app (C.const Y)
          (C.cp (C.app (C.const _) (C.app h₁ h₂)) (C.cp (C.const _) h₁))
      obtain ⟨Q,hQ,eQ⟩ := feedback ht
      let g : ULift.{u} Unit := ⟨()⟩
      have pick : Picker (h.l i a) (Q g) := by
        constructor
        · exact D1.mk fun σ t => hQ.atSub (σ := fun _ => g)
            (fun {_} _ => by exact σ (by trivial)) t
        · intro t
          have e : Q g t = V (t •ₐ Q g t) (l z) t := eQ g t
          refine e.trans ?_
          unfold V
          rw [hy,cp_eval,cp_eval,hl]
          change h.m i •ₐ a •ₐ (t •ₐ Q g t) •ₐ (t •ₐ V _ _ _) = _
          rw [← e,h.low i hi]
      obtain ⟨x,ex,eq⟩ := sync.use hP pick
      have ea := ex.trans (hPa x)
      have e : a = Q g (r a) := ea ▸ eq
      have f : Q g (r a) = V (r a •ₐ Q g (r a)) (l z) (r a) := eQ g (r a)
      rw [← e,hr] at f
      exact f.symm

include h sync hl hr hy in
theorem common (a : A) {Q : A → A} (hq : Picker (fun x => x) Q) : a = Q (r a) := by
  obtain ⟨P,hp,pa⟩ := h.transmit sync hl hr hy a n (Nat.le_refl _)
  have e : h.l n a = fun x => x := funext (h.finish a)
  rw [e] at hp
  obtain ⟨x,ex,eq⟩ := sync.use hp hq
  have ea := ex.trans (pa x)
  exact ea ▸ eq

include h sync hl hr in
theorem trivial : Subsingleton A := by
  obtain ⟨Y,hy⟩ := existsY A
  constructor
  intro a b
  let D := (closed A).up
  have pa : Picker (fun x => x) (fun t => Y •ₐ cp t (r b)) := by
    refine ⟨D.app (D.const Y) (D.cp (closed A).var (D.const _)),?_⟩
    intro t
    exact (hy _).trans (by rw [cp_eval,hr])
  have pb : Picker (fun x => x) (fun t => Y •ₐ cp (r a) t) := by
    refine ⟨D.app (D.const Y) (D.cp (D.const _) (closed A).var),?_⟩
    intro t
    exact (hy _).trans (by rw [cp_eval,hr])
  exact (h.common sync hl hr hy a pa).trans (h.common sync hl hr hy b pb).symm

/-- A chain of any finite length collapses the algebra. -/
theorem collapse (h : Chain A n) : Subsingleton A := by
  cases n with
  | zero => exact ⟨fun a b => (h.start a b).symm.trans (h.finish a b)⟩
  | succ d =>
    have sync : Sync (power d (h.L 0)) (power d (h.R d)) := by
      have hh : Sync (power d (h.L 0)) (power d (h.R (0+d))) := h.interval d 0 (by omega)
      rw [Nat.zero_add] at hh
      exact @hh
    exact h.trivial sync
      (power_id (f := h.L 0) (fun p x => (h.L_apply (by omega) p x).trans (h.start x p)) d)
      (power_id (f := h.R d) (fun p x => (h.R_apply (by omega) p x).trans (h.finish p x)) d)

end Chain
end Selinger

end

/-! ## Selinger.Walk -/

section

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

end

/-! ## Selinger.Polynomial -/

section

/-! # A preorder on polynomials generated by the edges of a poset -/

namespace Selinger
universe u v w
variable {A : Type u} {B : Type v} {V : Type w} {P : Type v}

/-- Applicative terms with coefficients in A and variables in V. -/
inductive Term (A : Type u) (V : Type w) where
  | val (a : A)
  | var (v : V)
  | ap (p q : Term A V)

def Term.eval [CA B] (c : A → B) (ρ : V → B) : Term A V → B
  | .val a => c a
  | .var v => ρ v
  | .ap p q => eval c ρ p •ₐ eval c ρ q

abbrev Poly (A : Type u) (P : Type v) := Term A (P ⊕ Nat)

namespace Poly
open Term Ctx
variable [CA A]

def coord (p : P) : Poly A P := var (.inl p)

inductive Below [LE P] : Poly A P → Poly A P → Prop
  | same {f g} (h : ∀ ρ, eval id ρ f = eval id ρ g) : Below f g
  | edge {p q : P} (h : p ≤ q) : Below (coord p) (coord q)
  | app {f g u v} (hf : Below f g) (hu : Below u v) : Below (ap f u) (ap g v)
  | trans {f g h} (p : Below f g) (q : Below g h) : Below f h

variable [LE P] {f g : Poly A P}

theorem Below.refl (f : Poly A P) : Below f f := .same fun _ => rfl

theorem Below.diagonal (h : Below f g) (a : A) :
    eval id (fun _ => a) f = eval id (fun _ => a) g := by
  induction h with
  | same e => exact e _
  | edge _ => rfl
  | app _ _ l r => simp only [eval,l,r]
  | trans _ _ l r => exact l.trans r

noncomputable def cut (q : P) (x y : A) : P ⊕ Nat → A := by
  classical
  exact Sum.elim (fun p => if p ≤ q then y else x) (fun _ => x)

theorem cut_poly (q : P) (f : Poly A P) :
    BinPoly (fun x y => eval id (cut q x y) f) := by
  classical
  induction f with
  | val a => exact (closed A).up.up.const a
  | var v =>
    cases v with
    | inr => exact (closed A).up.wk (closed A).var
    | inl p =>
      by_cases hp : p ≤ q
      · simp only [eval,cut,Sum.elim_inl,ite_eq_left hp]
        exact (closed A).up.var
      · simp only [eval,cut,Sum.elim_inl,ite_eq_right hp]
        exact (closed A).up.wk (closed A).var
  | ap _ _ ih jh => exact (closed A).up.up.app ih jh

variable [Std.IsPartialOrder P]

theorem Below.cut_walk (h : Below f g) (q : P) :
    Walk (fun x y => eval id (cut q x y) f) (fun x y => eval id (cut q x y) g) := by
  classical
  induction h with
  | same e => simp only [e]; exact .nil _
  | @edge p r e =>
    by_cases hr : r ≤ q
    · simp only [coord,eval,cut,Sum.elim_inl,ite_eq_left hr,ite_eq_left (Std.le_trans e hr)]
      exact .nil _
    · by_cases hp : p ≤ q
      · simp only [coord,eval,cut,Sum.elim_inl,ite_eq_left hp,ite_eq_right hr]
        exact .reverse
      · simp only [coord,eval,cut,Sum.elim_inl,ite_eq_right hp,ite_eq_right hr]
        exact .nil _
  | @app f g u v _ _ l r =>
    exact (l.appLeft (cut_poly q u)).trans (r.appRight (cut_poly q g))
  | trans _ _ l r => exact l.trans r

theorem reflect (nt : ¬ Subsingleton A) {p q : P}
    (h : Below (coord (A := A) p) (coord q)) : p ≤ q := by
  classical
  by_cases e : p ≤ q
  · exact e
  · have w := h.cut_walk q
    simp only [coord,eval,cut,Sum.elim_inl,ite_eq_right e,ite_eq_left (Std.le_refl q)] at w
    exact (nt w.collapse).elim

end Poly
end Selinger

end

/-! ## Selinger.Extension -/

section

/-! # Embedding a combinatory algebra and a prescribed poset -/

namespace Selinger
open Poly Term
universe u v w
variable {A : Type u} [CA A] {P : Type v} [LE P] {V : Type w}

def kernel (A : Type u) [CA A] (P : Type v) [LE P] : Setoid (Poly A P) where
  r p q := Below p q ∧ Below q p
  iseqv := ⟨fun _ => ⟨.refl _,.refl _⟩,fun h => ⟨h.2,h.1⟩,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

def Ext (A : Type u) [CA A] (P : Type v) [LE P] := Quotient (kernel A P)

namespace Ext

def mk (t : Poly A P) : Ext A P := Quotient.mk _ t

theorem rep (x : Ext A P) : ∃ f, mk f = x := Quotient.exists_rep x

theorem equal {p q : Poly A P} (h : ∀ ρ, eval id ρ p = eval id ρ q) : mk p = mk q :=
  Quotient.sound ⟨.same h,.same fun ρ => (h ρ).symm⟩

instance : LE (Ext A P) where
  le := Quotient.lift₂ (s₁ := kernel A P) (s₂ := kernel A P) Below (by
    intro a b c d h g
    exact propext ⟨fun w => h.2.trans (w.trans g.1),
      fun w => h.1.trans (w.trans g.2)⟩)

theorem mk_le (p q : Poly A P) : mk p ≤ mk q ↔ Below p q := Iff.rfl

instance : Std.IsPartialOrder (Ext A P) where
  le_refl x := by
    obtain ⟨p,rfl⟩ := rep x
    exact Below.refl p
  le_trans x y z := by
    obtain ⟨p,rfl⟩ := rep x
    obtain ⟨q,rfl⟩ := rep y
    obtain ⟨r,rfl⟩ := rep z
    exact fun h g => Below.trans h g
  le_antisymm x y := by
    obtain ⟨p,rfl⟩ := rep x
    obtain ⟨q,rfl⟩ := rep y
    exact fun h g => Quotient.sound ⟨h,g⟩

def apply (x y : Ext A P) : Ext A P :=
  Quotient.liftOn₂ (s₁ := kernel A P) (s₂ := kernel A P) x y (fun a b => mk (ap a b))
    (fun _ _ _ _ h g => Quotient.sound ⟨.app h.1 g.1,.app h.2 g.2⟩)

def old (P : Type v) [LE P] (a : A) : Ext A P := mk (val a)

def point (A : Type u) [CA A] (p : P) : Ext A P := mk (coord p)

instance : CA (Ext A P) where
  ap := apply
  k := old P CA.k
  s := old P CA.s
  k_eq x y := by
    obtain ⟨p,rfl⟩ := rep x
    obtain ⟨q,rfl⟩ := rep y
    exact equal (p := ap (ap (val CA.k) p) q) (q := p) (by simp [eval])
  s_eq x y z := by
    obtain ⟨p,rfl⟩ := rep x
    obtain ⟨q,rfl⟩ := rep y
    obtain ⟨r,rfl⟩ := rep z
    exact equal (p := ap (ap (ap (val CA.s) p) q) r) (q := ap (ap p r) (ap q r))
      (by simp [eval])

theorem mono {x y z w : Ext A P} (h : x ≤ y) (g : z ≤ w) : x •ₐ z ≤ y •ₐ w := by
  obtain ⟨p,rfl⟩ := rep x
  obtain ⟨q,rfl⟩ := rep y
  obtain ⟨r,rfl⟩ := rep z
  obtain ⟨t,rfl⟩ := rep w
  exact Below.app h g

theorem old_k : old P (CA.k : A) = CA.k := rfl
theorem old_s : old P (CA.s : A) = CA.s := rfl
theorem old_app (x y : A) : old P (x •ₐ y) = old P x •ₐ old P y :=
  equal (p := val (x •ₐ y)) (q := ap (val x) (val y)) fun _ => rfl

theorem antichain (x y : A) : old P x ≤ old P y ↔ x = y := by
  constructor
  · intro h
    exact Below.diagonal (f := val x) (g := val y) (P := P) h x
  · rintro rfl
    exact Std.le_refl _

theorem old_injective : Function.Injective (old (A := A) P) :=
  fun x y h => (antichain (P := P) x y).mp (h ▸ Std.le_refl _)

theorem order_embedding [Std.IsPartialOrder P] (nt : ¬ Subsingleton A) (p q : P) :
    point A p ≤ point A q ↔ p ≤ q :=
  ⟨Poly.reflect nt, Below.edge⟩

theorem point_injective [Std.IsPartialOrder P] (nt : ¬ Subsingleton A) :
    Function.Injective (point (P := P) A) := by
  intro p q h
  exact Std.le_antisymm ((order_embedding nt p q).mp (h ▸ Std.le_refl _))
    ((order_embedding nt q p).mp (h ▸ Std.le_refl _))

/-- Replace variables by representatives of their values in the extension. -/
def inst (ρ : V → Poly A P) : Term A V → Poly A P
  | val a => val a
  | var i => ρ i
  | ap t u => ap (inst ρ t) (inst ρ u)

omit [LE P] in
theorem eval_inst (ρ : V → Poly A P) (t : Term A V) (v : P ⊕ Nat → A) :
    eval id v (inst ρ t) = eval id (fun i => eval id v (ρ i)) t := by
  induction t <;> simp_all [eval, inst]

theorem eval_mk (ρ : V → Poly A P) (t : Term A V) :
    eval (old P) (fun i => mk (ρ i)) t = mk (inst ρ t) := by
  induction t with
  | val | var => rfl
  | ap t u ht hu => rw [eval,ht,hu]; rfl

theorem eval_old (ρ : V → A) (t : Term A V) :
    eval (old P) (fun i => old P (ρ i)) t = old P (eval id ρ t) := by
  induction t with
  | val | var => rfl
  | ap t u ht hu => rw [eval,eval,ht,hu,old_app]

/-- All identities, including ones with any named coefficients, are preserved
    and reflected. -/
theorem identities (p q : Term A V) :
    (∀ ρ, eval (old P) ρ p = eval (old P) ρ q) ↔ (∀ ρ, eval id ρ p = eval id ρ q) := by
  constructor
  · intro h ρ
    apply old_injective (P := P)
    rw [← eval_old, ← eval_old]
    exact h _
  · intro h ρ
    let f : V → Poly A P := fun i => Classical.choose (rep (ρ i))
    have e : ρ = fun i => mk (f i) := funext fun i => (Classical.choose_spec (rep (ρ i))).symm
    rw [e,eval_mk,eval_mk]
    exact equal fun v => by rw [eval_inst,eval_inst,h]

end Ext
end Selinger

end

/-! ## Selinger.LambdaOrder -/

section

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

end

/-! ## Selinger.OpenModel -/

section

/-! # The open term model and weak extensionality -/

namespace Selinger
universe u
variable {C : Type u}

namespace Lm
def K : Lm C := lam (lam (var 1))
def S : Lm C := lam (lam (lam ((var 2 ⬝ var 0) ⬝ (var 1 ⬝ var 0))))
def I : Lm C := S ⬝ K ⬝ K
def exp (t : Lm C) := lam (ren Nat.succ t ⬝ var 0)
end Lm

open Lm

namespace Theory
variable (T : Theory C)

theorem K_one (a : Lm C) : T.eq (K ⬝ a) (Lm.lam (ren Nat.succ a)) :=
  T.beta _ _

theorem K_two (a b : Lm C) : T.eq (K ⬝ a ⬝ b) a := by
  refine T.equiv.trans (T.app (T.K_one a) (T.equiv.refl b)) ?_
  simpa only [inst_ren] using T.beta (ren Nat.succ a) b

theorem S_one (a : Lm C) :
    T.eq (S ⬝ a) (Lm.lam (Lm.lam
      (ren Nat.succ (ren Nat.succ a) ⬝ var 0 ⬝ (var 1 ⬝ var 0)))) :=
  T.beta _ _

theorem S_two (a b : Lm C) : T.eq (S ⬝ a ⬝ b)
    (Lm.lam (ren Nat.succ a ⬝ var 0 ⬝ (ren Nat.succ b ⬝ var 0))) := by
  refine T.equiv.trans (T.app (T.S_one a) (T.equiv.refl b))
    (T.equiv.trans (T.beta _ _) ?_)
  change T.eq
    (Lm.lam (sub (liftSub (push b var)) (ren Nat.succ (ren Nat.succ a))
      ⬝ var 0 ⬝ (ren Nat.succ b ⬝ var 0))) _
  rw [sub_ren]
  have e : (fun i => liftSub (push b var) i.succ) = fun i => ren Nat.succ (push b var i) := rfl
  rw [e, ← ren_sub, show sub (push b var) (ren Nat.succ a) = a from inst_ren a b]
  exact T.equiv.refl _

theorem S_three (a b c : Lm C) : T.eq (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c)) := by
  refine T.equiv.trans (T.app (T.S_two a b) (T.equiv.refl c))
    (T.equiv.trans (T.beta _ _) ?_)
  change T.eq (inst (ren Nat.succ a) c ⬝ c ⬝ (inst (ren Nat.succ b) c ⬝ c)) _
  rw [inst_ren,inst_ren]
  exact T.equiv.refl _

theorem I_one (a : Lm C) : T.eq (I ⬝ a) a :=
  T.equiv.trans (T.S_three K K a) (T.K_two _ _)

theorem expand (t : Lm C) : T.eq (S ⬝ (K ⬝ I) ⬝ t) (exp t) := by
  refine T.equiv.trans (T.S_two _ _) (T.lam ?_)
  change T.eq (K ⬝ I ⬝ var 0 ⬝ (ren Nat.succ t ⬝ var 0)) _
  exact T.equiv.trans (T.app (T.K_two _ _) (T.equiv.refl _)) (T.I_one _)

theorem exp_lam (b : Lm C) : T.eq (exp (Lm.lam b)) (Lm.lam b) := by
  apply T.lam
  refine T.equiv.trans (T.beta _ _) ?_
  change T.eq (inst (ren (liftRen Nat.succ) b) (var 0)) b
  rw [inst,sub_ren]
  have e : (fun i => push (var (C := C) 0) var (liftRen Nat.succ i)) =
      fun i => var (liftRen (fun j => j) i) := by funext i; cases i <;> rfl
  rw [e, sub_as_ren]
  have e' : liftRen (fun j => j) = id := by funext i; cases i <;> rfl
  rw [e', ← sub_as_ren, show (fun i => var (C := C) (id i)) = var from rfl, sub_var]
  exact T.equiv.refl _

def setoid : Setoid (Lm C) := ⟨T.eq,T.equiv⟩

def Open := Quotient T.setoid
def cl (t : Lm C) : T.Open := Quotient.mk T.setoid t

theorem rep (a : T.Open) : ∃ t, T.cl t = a := Quotient.exists_rep a

theorem cl_eq {t u : Lm C} : T.cl t = T.cl u ↔ T.eq t u :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := T.setoid) h⟩

instance : CA T.Open where
  ap x y := Quotient.liftOn₂ (s₁ := T.setoid) (s₂ := T.setoid) x y (fun t u => T.cl (t ⬝ u))
    (fun _ _ _ _ ht hu => T.cl_eq.mpr (T.app ht hu))
  k := T.cl K
  s := T.cl S
  k_eq x y := by
    obtain ⟨a,rfl⟩ := T.rep x
    obtain ⟨b,rfl⟩ := T.rep y
    exact T.cl_eq.mpr (T.K_two a b)
  s_eq x y z := by
    obtain ⟨a,rfl⟩ := T.rep x
    obtain ⟨b,rfl⟩ := T.rep y
    obtain ⟨c,rfl⟩ := T.rep z
    exact T.cl_eq.mpr (T.S_three a b c)

theorem nontrivial (h : T.Consistent) : ¬ Subsingleton T.Open := by
  obtain ⟨a,b,e⟩ := h
  exact fun h' => e (T.cl_eq.mp (h'.elim _ _))

theorem cl_app (a b : Lm C) : T.cl (a ⬝ b) = T.cl a •ₐ T.cl b := rfl

theorem one_cl (t : Lm C) : one •ₐ T.cl t = T.cl (exp t) := T.cl_eq.mpr (T.expand t)

theorem one_lam (t : Lm C) : one •ₐ T.cl (Lm.lam t) = T.cl (Lm.lam t) :=
  (T.one_cl _).trans (T.cl_eq.mpr (T.exp_lam t))

theorem ms : MeyerScott T.Open := by
  intro x y h
  obtain ⟨a,rfl⟩ := T.rep x
  obtain ⟨b,rfl⟩ := T.rep y
  let j := max a.bound b.bound
  let σ : Nat → Lm C := fun i => if i = j then var 0 else var (i+1)
  have fresh (t : Lm C) (hj : t.bound ≤ j) : sub σ t = ren Nat.succ t := by
    rw [← sub_as_ren]
    exact sub_agree t fun i hi => by simp [σ, show i ≠ j by omega]
  have e : T.eq (a ⬝ var j) (b ⬝ var j) := T.cl_eq.mp (h (T.cl (var j)))
  have g := T.sub_congr e σ
  simp only [sub,fresh a (Nat.le_max_left _ _),fresh b (Nat.le_max_right _ _),
    show σ j = var 0 by simp [σ]] at g
  rw [T.one_cl,T.one_cl]
  exact T.cl_eq.mpr (T.lam g)

end Theory
end Selinger

end

/-! ## Selinger.Semantics -/

section

/-! # Lambda semantics and its exact equational and order theories -/

namespace Selinger
universe u v w
variable {C : Type u} {A : Type v} {B : Type w}

structure Model (C : Type u) (A : Type v) [CA A] where
  const : C → A
  val : (Nat → A) → Lm C → A
  var : ∀ ρ i, val ρ (.var i) = ρ i
  con : ∀ ρ c, val ρ (.con c) = const c
  app : ∀ ρ t u, val ρ (t ⬝ u) = val ρ t •ₐ val ρ u
  lam : ∀ ρ t a, val ρ (.lam t) •ₐ a = val (push a ρ) t
  norm : ∀ ρ t, one •ₐ val ρ (.lam t) = val ρ (.lam t)
  kval : ∀ ρ, val ρ Lm.K = CA.k
  sval : ∀ ρ, val ρ Lm.S = CA.s
  ms : MeyerScott A

structure OrderedModel (C : Type u) (A : Type v) [CA A] [LE A] extends Model C A where
  mono : ∀ {a b c d : A}, a ≤ b → c ≤ d → a •ₐ c ≤ b •ₐ d
  absOrder : LambdaOrder A

namespace Model
variable [CA A] (M : Model C A)
open Lm

theorem xi {t u : Lm C} {ρ σ : Nat → A}
    (h : ∀ a, M.val (push a ρ) t = M.val (push a σ) u) :
    M.val ρ (.lam t) = M.val σ (.lam u) := by
  rw [← M.norm ρ t, ← M.norm σ u]
  exact M.ms _ _ fun x => by rw [M.lam,M.lam,h]

theorem rename (ρ : Nat → A) (t : Lm C) (f : Nat → Nat) :
    M.val ρ (ren f t) = M.val (fun i => ρ (f i)) t := by
  induction t generalizing ρ f with
  | var | con => simp [ren,M.var,M.con]
  | app t u ht hu => rw [ren,M.app,M.app,ht,hu]
  | lam t ih =>
    rw [ren]
    apply M.xi
    intro a
    rw [ih]
    congr 1
    funext i; cases i <;> rfl

theorem substitute (ρ : Nat → A) (t : Lm C) (σ : Nat → Lm C) :
    M.val ρ (sub σ t) = M.val (fun i => M.val ρ (σ i)) t := by
  induction t generalizing ρ σ with
  | var => rw [sub,M.var]
  | con => rw [sub,M.con,M.con]
  | app t u ht hu => rw [sub,M.app,M.app,ht,hu]
  | lam t ih =>
    rw [sub]
    apply M.xi
    intro a
    rw [ih]
    congr 1
    funext i
    cases i with
    | zero => exact M.var _ _
    | succ i => exact M.rename (push a ρ) (σ i) Nat.succ

theorem beta (ρ : Nat → A) (t u : Lm C) :
    M.val ρ (.lam t ⬝ u) = M.val ρ (inst t u) := by
  rw [M.app,M.lam,inst,M.substitute]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (M.var ρ i).symm

end Model

namespace OrderedModel
variable [CA A] [LE A] [Std.IsPartialOrder A] (M : OrderedModel C A)

omit [Std.IsPartialOrder A] in
theorem xi {t u : Lm C} {ρ σ : Nat → A}
    (h : ∀ a, M.val (push a ρ) t ≤ M.val (push a σ) u) :
    M.val ρ (.lam t) ≤ M.val σ (.lam u) := by
  rw [← M.norm ρ t, ← M.norm σ u]
  exact M.absOrder _ _ fun x => by rw [M.lam,M.lam]; exact h _

theorem monotone (t : Lm C) {ρ σ : Nat → A} (le : ∀ i, ρ i ≤ σ i) :
    M.val ρ t ≤ M.val σ t := by
  induction t generalizing ρ σ with
  | var => rw [M.var,M.var]; apply le
  | con => rw [M.con,M.con]; apply Std.le_refl
  | app t u ht hu => rw [M.app,M.app]; exact M.mono (ht le) (hu le)
  | lam t ih =>
    apply M.xi
    intro a
    apply ih
    rintro (_|i)
    · exact Std.le_refl _
    · exact le i

end OrderedModel

namespace Term
variable [CA A] [CA B]

/-- Lambda abstraction compiles to a normalized bracket abstraction on
    applicative polynomials. -/
def bracket : Term A Nat → Term A Nat
  | var 0 => val ident
  | var (i+1) => ap (val CA.k) (var i)
  | val a => ap (val CA.k) (val a)
  | ap t u => ap (ap (val CA.s) (bracket t)) (bracket u)

def code (c : C → A) : Lm C → Term A Nat
  | .var i => var i
  | .con a => val (c a)
  | .app t u => ap (code c t) (code c u)
  | .lam t => ap (val one) (bracket (code c t))

theorem bracket_eval (j : A → B) (hk : j CA.k = CA.k) (hs : j CA.s = CA.s)
    (hi : j ident = ident) (ρ : Nat → B) (a : B) (p : Term A Nat) :
    eval j ρ (bracket p) •ₐ a = eval j (push a ρ) p := by
  induction p with
  | var i => cases i <;> simp [bracket,eval,push,hk,hi]
  | val => simp [bracket,eval,hk]
  | ap _ _ ih jh => simp [bracket,eval,hs,ih,jh]

end Term

namespace Theory
open Term Lm
variable (T : Theory C)

def name (c : C) : T.Open := T.cl (.con c)

theorem compute (σ : Nat → Lm C) (t : Lm C) :
    eval id (fun i => T.cl (σ i)) (code T.name t) = T.cl (sub σ t) := by
  induction t generalizing σ with
  | var | con => rfl
  | app t u ht hu => rw [code,eval,ht,hu,sub,T.cl_app]
  | lam t ih =>
    rw [code,eval,eval,id_eq,sub,← T.one_lam]
    apply T.ms
    intro a
    obtain ⟨w,rfl⟩ := T.rep a
    rw [bracket_eval id rfl rfl rfl,← T.cl_app]
    have e : push (T.cl w) (fun i => T.cl (σ i)) = fun i => T.cl (push w σ i) := by
      funext i; cases i <;> rfl
    rw [e,ih]
    exact T.cl_eq.mpr (T.equiv.symm (by simpa only [inst_lift] using T.beta (sub (liftSub σ) t) w))

theorem realizes (t u : Lm C) :
    (∀ ρ, eval id ρ (code T.name t) = eval id ρ (code T.name u)) ↔ T.eq t u := by
  constructor
  · intro e
    have h := e (fun i => T.cl (var i))
    rw [T.compute var,T.compute var,sub_var,sub_var] at h
    exact T.cl_eq.mp h
  · intro e ρ
    let σ : Nat → Lm C := fun i => Classical.choose (T.rep (ρ i))
    have er : ρ = fun i => T.cl (σ i) := funext fun i => (Classical.choose_spec (T.rep (ρ i))).symm
    rw [er,T.compute,T.compute]
    exact T.cl_eq.mpr (T.sub_congr e σ)

variable (P : Type v) [LE P]

def ordered : OrderedModel C (Ext T.Open P) where
  const c := Ext.old P (T.name c)
  val ρ t := eval (Ext.old P) ρ (code T.name t)
  var _ _ := rfl
  con _ _ := rfl
  app _ _ _ := rfl
  lam ρ t a := by
    have hi : Ext.old P (ident : T.Open) = ident := by
      simp only [ident,Ext.old_app,Ext.old_s,Ext.old_k]
    rw [code,eval,eval,Ext.old_one,one_apply,bracket_eval _ Ext.old_k Ext.old_s hi]
  norm ρ t := by
    rw [code,eval,eval,Ext.old_one]
    exact (Ext.lambdaOrder T.ms).ms _ _ (fun x => by rw [one_apply])
  kval ρ := by
    have eq : ∀ σ, eval (Ext.old P) σ (code T.name K) = eval (Ext.old P) σ (Term.val CA.k) := by
      apply (Ext.identities _ _).mpr
      intro σ
      let f := fun i => Classical.choose (T.rep (σ i))
      have e : σ = fun i => T.cl (f i) := funext fun i => (Classical.choose_spec (T.rep (σ i))).symm
      rw [e,T.compute]
      rfl
    exact eq ρ
  sval ρ := by
    have eq : ∀ σ, eval (Ext.old P) σ (code T.name S) = eval (Ext.old P) σ (Term.val CA.s) := by
      apply (Ext.identities _ _).mpr
      intro σ
      let f := fun i => Classical.choose (T.rep (σ i))
      have e : σ = fun i => T.cl (f i) := funext fun i => (Classical.choose_spec (T.rep (σ i))).symm
      rw [e,T.compute]
      rfl
    exact eq ρ
  ms := (Ext.lambdaOrder T.ms).ms
  mono := Ext.mono
  absOrder := Ext.lambdaOrder T.ms

theorem exact_theory (t u : Lm C) :
    (∀ ρ, (T.ordered P).val ρ t = (T.ordered P).val ρ u) ↔ T.eq t u :=
  (Ext.identities (P := P) _ _).trans (T.realizes _ _)

theorem exact_order (t u : Lm C) :
    (∀ ρ, (T.ordered P).val ρ t ≤ (T.ordered P).val ρ u) ↔ T.eq t u := by
  constructor
  · intro e
    apply (T.realizes t u).mp
    intro ρ
    have h := e (fun i => Ext.old P (ρ i))
    change eval (Ext.old P) _ (code T.name t) ≤ eval (Ext.old P) _ (code T.name u) at h
    rwa [Ext.eval_old,Ext.eval_old,Ext.antichain] at h
  · intro h ρ
    rw [(T.exact_theory P t u).mpr h ρ]
    exact Std.le_refl _

end Theory
end Selinger

end

/-! ## Selinger.Closed -/

section

/-! # Presentation by a set of closed equations -/

namespace Selinger
universe u v
variable {C : Type u}

abbrev Closed (C : Type u) := { t : Lm C // t.bound = 0 }

/-- Ordinary equational derivability from a relation on closed terms. -/
inductive Derives (E : Closed C → Closed C → Prop) : Lm C → Lm C → Prop
  | given (a b : Closed C) (e : E a b) : Derives E a.val b.val
  | beta (t a : Lm C) : Derives E (.lam t ⬝ a) (t.inst a)
  | refl (a : Lm C) : Derives E a a
  | symm {a b} (h : Derives E a b) : Derives E b a
  | trans {a b c} (h : Derives E a b) (k : Derives E b c) : Derives E a c
  | app {t u a b} (h : Derives E t u) (k : Derives E a b) : Derives E (t ⬝ a) (u ⬝ b)
  | lam {t u} (h : Derives E t u) : Derives E (.lam t) (.lam u)

def generated (E : Closed C → Closed C → Prop) : Theory C where
  eq := Derives E
  equiv := ⟨.refl, .symm, .trans⟩
  app := .app
  lam := .lam
  beta := .beta

structure ClosedTheory (C : Type u) where
  eq : Closed C → Closed C → Prop
  closed : ∀ t u : Closed C, Derives eq t.val u.val → eq t u

def ClosedTheory.Consistent (T : ClosedTheory C) := ∃ t u, ¬ T.eq t u

theorem ClosedTheory.consistent (T : ClosedTheory C) (h : T.Consistent) :
    (generated T.eq).Consistent := by
  obtain ⟨t,u,e⟩ := h
  exact ⟨t.val,u.val,fun d => e (T.closed t u d)⟩

theorem Model.closed_eq {A : Type v} [CA A] (M : Model C A) (t : Closed C) (ρ σ : Nat → A) :
    M.val ρ t.val = M.val σ t.val := by
  have agree (u : Lm C) {v w : Nat → A} (h : ∀ i, i < u.bound → v i = w i) :
      M.val v u = M.val w u := by
    induction u generalizing v w with
    | var i => rw [M.var,M.var]; exact h i (by simp [Lm.bound])
    | con => rw [M.con,M.con]
    | app t u ht hu =>
      simp only [Lm.bound] at h
      rw [M.app,M.app,ht (v := v) (w := w) (by intros; apply h; omega),
        hu (v := v) (w := w) (by intros; apply h; omega)]
    | lam t ih =>
      apply M.xi
      intro a
      apply ih
      simp only [Lm.bound] at h
      rintro (_|i) hi
      · rfl
      · exact h i (by omega)
  exact agree t.val fun _ hi => by rw [t.property] at hi; omega

end Selinger

end

/-! ## Selinger -/

section

/-!
# Order completeness of untyped lambda calculus

The algebraic results are `noChain`, `extension`, and `plotkin`.
The model construction is stated in `realize`. The open and closed versions
of Selinger's question are answered by `order_complete` and `closed_order_complete`.
-/

namespace Selinger
universe u v w

theorem noChain {A : Type u} [CA A] {n : Nat} (h : Chain A n) : Subsingleton A :=
  h.collapse

theorem extension {A : Type u} [CA A] (nt : ¬ Subsingleton A)
    (P : Type v) [LE P] [Std.IsPartialOrder P] :
    ∃ (B : Type (max u v)) (_ : CA B) (_ : LE B) (_ : Std.IsPartialOrder B)
      (ι : A → B) (e : P → B),
      Function.Injective ι ∧ ι CA.k = CA.k ∧ ι CA.s = CA.s ∧
      (∀ a b, ι (a •ₐ b) = ι a •ₐ ι b) ∧ (∀ a b, ι a ≤ ι b ↔ a = b) ∧
      Function.Injective e ∧ (∀ p q, e p ≤ e q ↔ p ≤ q) ∧
      (∀ a b c d : B, a ≤ b → c ≤ d → a •ₐ c ≤ b •ₐ d) ∧
      (∀ (V : Type w) (t u : Term A V),
        (∀ ρ, t.eval ι ρ = u.eval ι ρ) ↔ (∀ ρ, t.eval id ρ = u.eval id ρ)) ∧
      (MeyerScott A → LambdaOrder B) :=
  ⟨Ext A P, inferInstance, inferInstance, inferInstance, Ext.old P, Ext.point A,
    Ext.old_injective, Ext.old_k, Ext.old_s, Ext.old_app, Ext.antichain,
    Ext.point_injective nt, Ext.order_embedding nt, fun _ _ _ _ => Ext.mono,
    fun _ => Ext.identities, Ext.lambdaOrder⟩

/-- Plotkin's embedding question, preserving extensionality in the target. -/
theorem plotkin {A : Type u} [CA A] (nt : ¬ Subsingleton A) (h : Extensional A) :
    ∃ (B : Type u) (_ : CA B) (_ : LE B) (_ : Std.IsPartialOrder B) (ι : A → B),
      Function.Injective ι ∧ ι CA.k = CA.k ∧ ι CA.s = CA.s ∧
      (∀ a b, ι (a •ₐ b) = ι a •ₐ ι b) ∧ (∃ a b : B, a ≤ b ∧ a ≠ b) ∧
      (∀ a b c d : B, a ≤ b → c ≤ d → a •ₐ c ≤ b •ₐ d) ∧ Extensional B ∧
      (∀ a b : B, a ≤ b ↔ ∀ z, a •ₐ z ≤ b •ₐ z) :=
  ⟨Ext A Nat, inferInstance, inferInstance, inferInstance, Ext.old Nat,
    Ext.old_injective, Ext.old_k, Ext.old_s, Ext.old_app,
    ⟨Ext.point A 0, Ext.point A 1, (Ext.order_embedding nt (0 : Nat) 1).mpr (by decide),
      fun e => Nat.zero_ne_one (Ext.point_injective nt e)⟩,
    fun _ _ _ _ => Ext.mono, Ext.extensional h, Ext.pointwise h⟩

theorem realize {C : Type u} (T : Theory C) (h : T.Consistent)
    (P : Type v) [LE P] [Std.IsPartialOrder P] :
    ∃ (A : Type (max u v)) (_ : CA A) (_ : LE A) (_ : Std.IsPartialOrder A)
      (M : OrderedModel C A) (e : P → A),
      Function.Injective e ∧ (∀ p q, e p ≤ e q ↔ p ≤ q) ∧
      (∀ t u, (∀ ρ, M.val ρ t = M.val ρ u) ↔ T.eq t u) ∧
      (∀ t u, (∀ ρ, M.val ρ t ≤ M.val ρ u) ↔ T.eq t u) :=
  ⟨Ext T.Open P, inferInstance, inferInstance, inferInstance, T.ordered P,
    Ext.point T.Open, Ext.point_injective (T.nontrivial h),
    Ext.order_embedding (T.nontrivial h), T.exact_theory P, T.exact_order P⟩

theorem order_complete {C : Type u} (T : Theory C) (h : T.Consistent) :
    ∃ (A : Type u) (_ : CA A) (_ : LE A) (_ : Std.IsPartialOrder A)
      (M : OrderedModel C A), (∃ a b : A, a ≤ b ∧ a ≠ b) ∧
      (∀ t u, (∀ ρ, M.val ρ t = M.val ρ u) ↔ T.eq t u) ∧
      (∀ t u, (∀ ρ, M.val ρ t ≤ M.val ρ u) ↔ T.eq t u) := by
  obtain ⟨A,ca,le,po,M,e,inj,ord,eq,ineq⟩ := realize T h Nat
  exact ⟨A,ca,le,po,M,⟨e 0,e 1,(ord 0 1).mpr (by decide),
    fun h => Nat.zero_ne_one (inj h)⟩,eq,ineq⟩

/-- The same conclusion when the input theory is given on closed terms. -/
theorem closed_order_complete {C : Type u} (T : ClosedTheory C) (h : T.Consistent) :
    ∃ (A : Type u) (_ : CA A) (_ : LE A) (_ : Std.IsPartialOrder A)
      (M : OrderedModel C A), (∃ a b : A, a ≤ b ∧ a ≠ b) ∧
      ∀ (t u : Closed C) (ρ : Nat → A), M.val ρ t.val = M.val ρ u.val ↔ T.eq t u := by
  obtain ⟨A,ca,le,po,M,pair,eq,_⟩ := order_complete _ (T.consistent h)
  refine ⟨A,ca,le,po,M,pair,?_⟩
  intro t u ρ
  constructor
  · intro e
    apply T.closed
    apply (eq t.val u.val).mp
    intro σ
    rw [M.closed_eq t σ ρ,M.closed_eq u σ ρ,e]
  · intro e
    exact (eq _ _).mpr (Derives.given t u e) ρ

end Selinger

end

/-! ## Audit -/

section

#print Selinger.CA
#print Selinger.Chain
#print Selinger.Theory
#print Selinger.Theory.Consistent
#print Selinger.ClosedTheory
#print Selinger.ClosedTheory.Consistent
#print Selinger.Model
#print Selinger.LambdaOrder
#print Selinger.OrderedModel
#check Selinger.noChain
#check Selinger.extension
#check Selinger.plotkin
#check Selinger.realize
#check Selinger.order_complete
#check Selinger.closed_order_complete

#print axioms Selinger.noChain
#print axioms Selinger.extension
#print axioms Selinger.plotkin
#print axioms Selinger.realize
#print axioms Selinger.order_complete
#print axioms Selinger.closed_order_complete
#print axioms Selinger.Model.beta
#print axioms Selinger.Model.substitute
#print axioms Selinger.OrderedModel.monotone
#print axioms Selinger.OrderedModel.xi

end
