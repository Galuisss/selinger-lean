import Init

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
