import Selinger.Polynomial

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
