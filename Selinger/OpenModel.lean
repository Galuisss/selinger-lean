import Selinger.Syntax
import Selinger.LambdaOrder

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
