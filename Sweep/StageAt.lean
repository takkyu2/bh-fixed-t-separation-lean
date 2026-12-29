module

public import Sweep.LaneRoot
public import Sweep.CircuitPlan
public import Sweep.BlockScreen

/-! # A translated spatial chart at any chosen strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Wind Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) (b : Fin (k+1)) {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A : Point → Prop}


def stageAt : Atlas B.Mark ((k+1)*p) N M H where
  machine := (Lane.level (B.panel ha.follows) α).machine ξ
  clock := (Lane.level (B.panel ha.follows) α).clocked ξ
  name x := Lane.join b (B.localName h π b (wrap L x + off))
  home u := coords (B.station h π u - off)
  time X := w X ∘ α
  pick X := B.observe α b (sceneAt g off X)

omit [NeZero (3*H)] in
theorem stage_pair (w' : Point → τ → Chime (3*H)) :
    Twin (B.stageAt h b α ha g off w ξ)
      (B.stageAt h b ((reflectTime N M).trans α) ha g off w' ξ⁻¹) (mirrorWire N M ξ) :=
  ⟨rfl,rfl,mirror_cuts ξ,mirror_inner ξ,fun c =>
    (Lane.fold (B.panel ha.follows)).reverse_machine α c ξ⟩

omit [NeZero (3*H)] in
theorem stage_root {D : Calendar τ l₀ d} (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (a : Fin p) (c : Toss B.Mark) :
    RootRead ℓ A (B.stageAt h b α ha g 0 w (Lane.next k (turn π)))
      (Lane.initial k N M a) c (offsetPerm (B.contacts.replace c π) (h.cut b) a)
        (Recut.entry (h.time b 0) B (B.contacts.replace c π)) := by
  intro _ _ x _ hs
  change (Lane.vehicle (B.panel ha.follows) α c (turn π)).SameCycle _
    ((0,0),Lane.join b (B.localName h π b (wrap L x + 0)))
  rw [add_zero]
  exact B.through ha.follows c h α hcal ho a b _ hs

theorem stage_sound (hf : B.Framed h) {X : Point} {q : ℕ}
    (hz : Zone H L X) (hu : B.BlockShows h b (sceneAt g off X) (w X))
    (hp : Screen R b₀ k₀ j q a θ (w X ∘ α)) :
    (B.stageAt h b α ha g off w ξ).OpenSound (256*R) X := by
  let F := B.stageAt h b α ha g off w ξ
  have he : F.seats X = B.badge h π b (sceneAt g off X) := by
    funext u
    change Lane.join b (B.localName h π b (wrap L (venue H X u)+off)) = _
    rw [← local_loc g]; rfl
  refine ⟨hz.pad,hp.pace,?_,?_⟩
  · rw [show (B.stageAt h b α ha g off w ξ).seats X = _ from he]
    exact B.block_view h α hf ξ ha hu
  intro u hu'
  change coords (B.station h π (F.seats X u) - off) = _
  rw [he,badge,station_join,B.name_local h hf π (hu.1 _ ((sceneAt g off X).at_window hu')),local_flat hz]

variable [Fintype τ]

omit [NeZero p] [DecidableEq τ] in
theorem stage_screens {D : Calendar τ l₀ d} (hcal : B.cal = h.book D)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)
    (hA : ∀ X, ℓ.useful A X → h.pass B.cal b B.two B.large (sceneAt g off X).window
      ((hu.plan.run α).passes (sceneAt g off X).lens (tolerance ℓ.K) ℓ.a θ) B.bag) :
    ∃ w : Point → τ → Chime (3*H), ∀ X, ℓ.useful A X →
      Screen R b₀ k₀ j (tolerance ℓ.K) ℓ.a θ (w X ∘ α) ∧
        B.BlockShows h b (sceneAt g off X) (w X) := by
  have hh (X) : ∃ x : τ → Chime (3*H), ℓ.useful A X →
      Screen R b₀ k₀ j (tolerance ℓ.K) ℓ.a θ (x ∘ α) ∧ B.BlockShows h b (sceneAt g off X) x := by
    by_cases hp : ℓ.useful A X
    · obtain ⟨x,hx,hf⟩ := B.block_display h (F := sceneAt g off X) hcal (hu.plan.run α) (hA _ hp)
      exact ⟨x,fun _ => ⟨hu.plan.screen α hx,hf⟩⟩
    exact ⟨fun _ => none,fun he => (hp he).elim⟩
  choose w hw using hh
  exact ⟨w,hw⟩

theorem stage_season {η : ℝ} (hp : 0 < ε) (hη : ε ≤ η) (hf : B.Framed h) (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hr : RangeOK ℓ C S M)
    (hc : options M H ℓ.B ℓ.K * η^(ℓ.K/2) ≤ η^32768)
    (hw : ∀ X, ℓ.useful A X →
      Screen R b₀ k₀ j (tolerance ℓ.K) ℓ.a θ (w X ∘ α) ∧ B.BlockShows h b (sceneAt g off X) (w X)) :
    (B.stageAt h b α ha g off w ξ).OpenSeason ℓ (ℓ.useful A) C S η := by
  let F := (B.stageAt h b α ha g off w ξ)
  have hs (X) (ht : ℓ.useful A X) : F.OpenSound ℓ.B X := by
    rw [hu.speed]; exact B.stage_sound h b α ha g off w ξ hf (hz _ ht.1) (hw X ht).2 (hw X ht).1
  refine ⟨hc,hs,?_,?_,?_⟩
  · intro X hX Z hZ hn
    exact B.block_disjoint_seen h α (hw X hX).2 (hw Z hZ).2
      (local_far (hz X hX.1) (hz Z hZ.1) hn) g.side
  · intro X hX
    exact ((F.works_event (hw X hX).1.chance).trans hu.risk).trans (pow_le_pow_left₀ hp.le hη _)
  intro z h₁ hl h₂
  exact ((hs _ h₂).entry h₁ hl hu hr (hw _ h₂).1).trans (pow_le_pow_left₀ hp.le hη _)

end Book
end Mott
