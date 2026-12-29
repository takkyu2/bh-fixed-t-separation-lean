module

public import Sweep.BlockGates
public import Sweep.PlantPass

/-! # Comparison of the two local screens with the full physical circuit -/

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

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}

theorem block_sound (hf : B.Framed h) {X : Point} {q : ℕ}
    (hz : Zone H L X) (hu : B.BlockShows h b (g.scene X) (w b X))
    (hp : Screen R b₀ k₀ j q a θ (w b X ∘ α)) :
    ((B.plant h α ha g w ξ).atlas b).OpenSound (256*R) X := by
  let F := (B.plant h α ha g w ξ).atlas b
  have he : F.seats X = B.badge h π b (g.scene X) := by
    funext u
    change Lane.join b (B.localName h π b (wrap L (venue H X u))) = _
    rw [← g.scene_loc]; rfl
  refine ⟨hz.pad,hp.pace,?_,?_⟩
  · rw [show ((B.plant h α ha g w ξ).atlas b).seats X = _ from he]
    exact B.block_view h α hf ξ ha hu
  intro u hu'
  change coords (B.station h π (F.seats X u)) = _
  rw [he,badge,station_join,B.name_local h hf π (hu.1 _ ((g.scene X).at_window hu')),g.flat hz]

variable [Fintype τ]

omit [NeZero p] [DecidableEq τ] in
theorem block_screens {D : Calendar τ l₀ d} (hcal : B.cal = h.book D)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)
    (hA : ∀ b X, ℓ.useful (A₀ b) X → h.pass B.cal b B.two B.large (g.scene X).window
      ((hu.plan.run α).passes (g.scene X).lens (tolerance ℓ.K) ℓ.a θ) B.bag) :
    ∃ w : Fin (k+1) → Point → τ → Chime (3*H), ∀ b X, ℓ.useful (A₀ b) X →
      Screen R b₀ k₀ j (tolerance ℓ.K) ℓ.a θ (w b X ∘ α) ∧
        B.BlockShows h b (g.scene X) (w b X) := by
  have hh (b X) : ∃ x : τ → Chime (3*H), ℓ.useful (A₀ b) X →
      Screen R b₀ k₀ j (tolerance ℓ.K) ℓ.a θ (x ∘ α) ∧ B.BlockShows h b (g.scene X) x := by
    by_cases hp : ℓ.useful (A₀ b) X
    · obtain ⟨x,hx,hf⟩ := B.block_display h (F := g.scene X) hcal (hu.plan.run α) (hA _ _ hp)
      exact ⟨x,fun _ => ⟨hu.plan.screen α hx,hf⟩⟩
    exact ⟨fun _ => none,fun he => (hp he).elim⟩
  choose w hw using hh
  exact ⟨w,hw⟩

theorem block_season (hf : B.Framed h) (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hr : RangeOK ℓ C S M)
    (hc : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hw : ∀ b X, ℓ.useful (A₀ b) X →
      Screen R b₀ k₀ j (tolerance ℓ.K) ℓ.a θ (w b X ∘ α) ∧ B.BlockShows h b (g.scene X) (w b X))
    (b : Fin (k+1)) :
    ((B.plant h α ha g w ξ).atlas b).OpenSeason ℓ (ℓ.useful (A₀ b)) C S ε := by
  let F := (B.plant h α ha g w ξ).atlas b
  have hs (X) (ht : ℓ.useful (A₀ b) X) : F.OpenSound ℓ.B X := by
    rw [hu.speed]; exact B.block_sound h α ha g w ξ hf (hz _ ht.1) (hw b X ht).2 (hw b X ht).1
  refine ⟨hc,hs,?_,?_,?_⟩
  · intro X hX Z hZ hn
    exact B.block_disjoint_seen h α (hw b X hX).2 (hw b Z hZ).2
      (g.scene_far (hz X hX.1) (hz Z hZ.1) hn) g.side
  · intro X hX
    exact (F.works_event (hw b X hX).1.chance).trans hu.risk
  intro z h₁ hl h₂
  exact (hs _ h₂).entry h₁ hl hu hr (hw _ _ h₂).1

end Book
end Mott
