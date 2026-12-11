import Selinger.Codes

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
