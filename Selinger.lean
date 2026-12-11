import Selinger.Closed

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
