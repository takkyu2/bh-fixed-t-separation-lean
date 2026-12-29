module

public import Sweep.VigilDrive

/-! # Forward and reverse switch circuits with disjoint strip observations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero T]
def observe (b : Fin (k+1)) (F : Frame T L) : Picker B.Mark (Stamp N M) where
  get t := if h : ∃ i, B.watches F i ∧ B.trial i = (b,α t) then some h.choose else none
  single := by
    have he (t : Stamp N M) (i : B.Mark)
        (h : (if h : ∃ i, B.watches F i ∧ B.trial i = (b,α t) then some h.choose else none) =
          some i) : B.trial i = (b,α t) := by
      split at h
      next f => rw [← Option.some.inj h]; exact f.choose_spec.2
      contradiction
    intro s t i hs ht
    exact α.injective (congrArg Prod.snd ((he s i hs).symm.trans (he t i ht)))


omit [NeZero L] [NeZero T] in
theorem observed_group {F : Frame T L} (hi : (B.observe α b F).sees i) :
    B.group i = b := by
  obtain ⟨t,ht⟩ := hi
  simp only [observe] at ht
  split at ht
  next he =>
    rw [← Option.some.inj ht]
    exact congrArg Prod.fst he.choose_spec.2
  contradiction

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}

def plant : Stack B.Mark (Fin (k+1)) ((k+1)*p) N M H where
  machine := (Lane.level (B.panel ha.follows) α).machine ξ
  clock := (Lane.level (B.panel ha.follows) α).clocked ξ
  tag u := (Lane.view u).1
  name b x := Lane.join b (B.localName h π b (wrap L x))
  home _ u := coords (B.station h π u)
  time b X := w b X ∘ α
  pick b X := B.observe α b (g.scene X)
  assign b x := congrArg Prod.fst (Lane.view_join b (B.localName h π b (wrap L x)))

omit [NeZero (3*H)] in
theorem plant_twin (w' : Fin (k+1) → Point → τ → Chime (3*H)) (b) :
    Twin ((B.plant h α ha g w ξ).atlas b)
      ((B.plant h ((reflectTime N M).trans α) ha g w' ξ⁻¹).atlas b) (mirrorWire N M ξ) :=
  ⟨rfl,rfl,mirror_cuts ξ,mirror_inner ξ,fun c =>
    (Lane.fold (B.panel ha.follows)).reverse_machine α c ξ⟩

omit [NeZero (3*H)] in
theorem plant_different (ℓ : Layout H) (A₀ : Fin (k+1) → Point → Prop) :
    (B.plant h α ha g w ξ).Different ℓ A₀ := by
  intro i j hn X _ Y _ z hz hz'
  exact hn ((B.observed_group α (F := g.scene X) hz).symm.trans
    (B.observed_group α (F := g.scene Y) hz'))

omit [NeZero (3*H)] in
theorem plant_home (a : Fin p) :
    (B.plant h α ha g w ξ).homeAt (Lane.initial k N M a) = coords (B.address a) := by
  change coords (B.station h π (Lane.join 0 a)) = _
  rw [station_join,local_zero]

end Book
end Mott
