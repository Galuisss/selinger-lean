import Selinger.Semantics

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
