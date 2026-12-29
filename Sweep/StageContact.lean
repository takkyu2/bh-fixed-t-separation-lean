module

public import Sweep.ShortFlight

/-! # Identification of the physical input pair at a compressed gate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)


section
omit [Fintype τ] [NeZero L]

omit [NeZero p] [DecidableEq τ] in
theorem untag {u : Fin p} {f : Fin (κ+1)} (he : Lane.join f u = a) :
    u = (Lane.view a).2 := by rw [← he,Lane.view_join]

theorem at_gate (hi : InputOf (D.service α) j (h,a)) (hb : (Lane.view a).1 = b) :
    B.trial j = (b,α h) ∧ B.Input j (markPort D.π (B.path j).a (Lane.view a).2) := by
  change (α.symm (B.trial j).2,Lane.join (B.group j) (B.source D.π j)) = (h,a) ∨
    (α.symm (B.trial j).2,Lane.join (B.group j) (B.sink D.π j)) = (h,a) at hi
  simp only [Prod.mk.injEq,α.symm_apply_eq] at hi
  have he {v : Fin p} (hu : Lane.join (B.group j) v = a) : B.group j = b := by
    rw [← hu,Lane.view_join] at hb; exact hb
  rcases hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [← untag h₂]
    exact ⟨Prod.ext (he h₂) h₁,Or.inl (D.source_mark j)⟩
  rw [← untag h₂]
  exact ⟨Prod.ext (he h₂) h₁,Or.inr (D.sink_mark j)⟩

theorem gate_of_input (hi : B.Input j (markPort D.π l (Lane.view a).2))
    (ht : B.trial j = (b,α h)) (hb : (Lane.view a).1 = b) :
    InputOf (D.service α) j (h,a) := by
  change (α.symm (B.trial j).2,Lane.join (B.group j) (B.source D.π j)) = (h,a) ∨
    (α.symm (B.trial j).2,Lane.join (B.group j) (B.sink D.π j)) = (h,a)
  have he : past D.π (markPort D.π l (Lane.view a).2) = (Lane.view a).2 := by simp [past,markPort]
  have hg : B.group j = (Lane.view a).1 := (congrArg Prod.fst ht).trans hb.symm
  rw [ht,Equiv.symm_apply_apply,hg]
  rcases hi with hh|hh
  · rw [hh] at he
    left; rw [show B.source D.π j = _ from he,Lane.join_view]
  rw [hh] at he
  right; rw [show B.sink D.π j = _ from he,Lane.join_view]

theorem flip_at (hi : InputOf (D.service α) j (h,a)) (ht : h ≠ terminal N M)
    (he : ((D.service α).run D.c (h,a)).2 = a') :
    B.contacts.flip D.c (markPort D.π (B.path j).a (Lane.view a).2) = markPort D.π (B.path j).a (Lane.view a').2 ∧
    B.Input j (markPort D.π (B.path j).a (Lane.view a').2) := by
  let G := Lane.level (B.panel D.aligned.follows) α
  have hn : G.flip D.c (h,a) = (h,a') := by
    have h' : G.stepAt D.c h a = a' := by
      change (dial (seamOnly N M (Lane.next κ (Mott.turn D.π))) (G.flip D.c (h,a))).2 = a' at he
      rw [← G.step_apply] at he
      change (seamOnly N M (Lane.next κ (Mott.turn D.π)) h.1 h.2) (G.stepAt D.c h a) = a' at he
      simpa only [seamOnly,Prod.mk.eta,ite_eq_right ht,Perm.one_apply] using he
    rw [← G.step_apply,h']
  have hf : B.contacts.flip D.c (markPort D.π (B.path j).a (Lane.view a).2) = markPort D.π (B.path j).a (Lane.view a').2 := by
    change G.left j = (h,a) ∨ G.right j = (h,a) at hi
    rcases hi with hi|hi
    · rw [← hi,Pairs.flip_left] at hn
      have hs : B.source D.π j = (Lane.view a).2 := untag (congrArg Prod.snd hi)
      rw [← hs,D.source_mark]
      change B.contacts.flip D.c (B.contacts.left j) = _
      rw [Pairs.flip_left]
      split at hn <;> rename_i hh
      · rw [ite_eq_left hh,← show B.sink D.π j = (Lane.view a').2 from untag (congrArg Prod.snd hn),D.sink_mark]
        rfl
      rw [ite_eq_right hh,← show B.source D.π j = (Lane.view a').2 from untag (congrArg Prod.snd hn),D.source_mark]
      rfl
    rw [← hi,Pairs.flip_right] at hn
    have hs : B.sink D.π j = (Lane.view a).2 := untag (congrArg Prod.snd hi)
    rw [← hs,D.sink_mark]
    change B.contacts.flip D.c (B.contacts.right j) = _
    rw [Pairs.flip_right]
    split at hn <;> rename_i hh
    · rw [ite_eq_left hh,← show B.source D.π j = (Lane.view a').2 from untag (congrArg Prod.snd hn),D.source_mark]
      rfl
    rw [ite_eq_right hh,← show B.sink D.π j = (Lane.view a').2 from untag (congrArg Prod.snd hn),D.sink_mark]
    rfl
  exact ⟨hf,hf ▸ B.flip_input D.c (D.at_gate hi rfl).2⟩

theorem unmoved (hi : ∀ j, ¬InputOf (D.service α) j (h,a)) (ht : h ≠ terminal N M)
    (he : ((D.service α).run D.c (h,a)).2 = a') : a = a' := by
  let G := Lane.level (B.panel D.aligned.follows) α
  have hf : G.flip D.c (h,a) = (h,a) :=
    G.flip_other D.c _ (fun j he => hi j (Or.inl he.symm)) (fun j he => hi j (Or.inr he.symm))
  change (dial (seamOnly N M (Lane.next κ (Mott.turn D.π))) (G.flip D.c (h,a))).2 = a' at he
  rw [hf] at he
  change (seamOnly N M (Lane.next κ (Mott.turn D.π)) h.1 h.2) a = a' at he
  simpa only [seamOnly,Prod.mk.eta,ite_eq_right ht,Perm.one_apply] using he


end
end Mott.Wind.Signal

