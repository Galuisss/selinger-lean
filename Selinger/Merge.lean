import Selinger.HM
import Selinger.Selectors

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
