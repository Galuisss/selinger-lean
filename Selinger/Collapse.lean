import Selinger.Merge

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
