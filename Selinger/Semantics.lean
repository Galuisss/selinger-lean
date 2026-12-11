import Selinger.OpenModel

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
