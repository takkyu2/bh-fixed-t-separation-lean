module

public import Sweep.Mirror
public import Mott.Realization

/-! # Two orders of the same physical register -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)] [NeZero p] [DecidableEq τ]


variable [Fintype τ]

open Atlas



def Atlas.Layout.dual (ℓ : Layout H) (g : Garden H L) (cal : Calendar τ m d)
    (hk : 2 ≤ K) (hL : 3 ≤ L) (G G' : Programme τ (M+1) R b k₀ j)
    (θ : ℝ) (bag : Finset (Film (Site L) K n m)) (X : Point) :=
  X ∈ ℓ.blocks → cal.prefixPass hk hL (g.scene X).window
    (fun z => G.passes (g.scene X).lens (tolerance ℓ.K) ℓ.a θ z ∧
      G'.passes (g.scene X).lens (tolerance ℓ.K) ℓ.a θ z) bag

namespace Book
variable (B : Book τ L K n m p d) (g : Garden H L) (α : Stamp N M ≃ τ)
  {π : Reel p n m} (ha : B.Aligned π) {ℓ : Layout H} {A : Point → Prop}

variable (w : Point → τ → Chime (3*H)) (ξ : Wiring p)

def fieldAtlas : Atlas B.Mark p N M H where
  machine := (B.boardStage α ha.follows).machine ξ
  clock := (B.boardStage α ha.follows).clocked ξ
  home i := coords (B.address i)
  name x := B.name (wrap L x)
  time X := w X ∘ α
  pick X := B.scanner α (g.scene X)

variable {X x : Point}
omit [NeZero p] [DecidableEq τ] [Fintype τ] in
theorem shown_prior (hz : Zone H L (parent H x))
    (hf : B.PriorShows (g.scene (parent H x)) (w (parent H x))) :
    B.PriorSite (wrap L x) := hf.1 _ (g.middle hz)

omit [Fintype τ] in
theorem openSound (hz : Zone H L X) (hf : B.PriorShows (g.scene X) (w X))
    (hp : Screen R b k₀ j k a θ (w X ∘ α)) :
    (B.fieldAtlas g α ha w ξ).OpenSound (256*R) X := by
  let F := B.fieldAtlas g α ha w ξ
  have he : F.seats X = B.label (g.scene X) := by
    funext u; change B.name (wrap L (venue H X u)) = _
    rw [← g.scene_loc]; rfl
  refine ⟨hz.pad,hp.pace,?_,?_⟩
  · rw [show (B.fieldAtlas g α ha w ξ).seats X = _ from he]
    exact B.prior_view α ξ ha hf
  intro u hu
  change coords (B.address (F.seats X u)) = _
  rw [he,label,address,B.prior_name_site (hf.1 _ ((g.scene X).at_window hu)),g.flat hz]


omit [NeZero (3*H)] [Fintype τ] in
theorem two_fields (v : Point → τ → Chime (3*H)) :
    Atlas.Twin (B.fieldAtlas g α ha w ξ)
      (B.fieldAtlas g ((reflectTime N M).trans α) ha v ξ⁻¹) (mirrorWire N M ξ) :=
  ⟨rfl,rfl,mirror_cuts ξ,mirror_inner ξ,fun c =>
    (B.panel ha.follows).reverse_machine α c ξ⟩

omit [NeZero p] [DecidableEq τ] in
theorem prefix_screens (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hA : ∀ X, ℓ.useful A X → B.cal.prefixPass B.two B.large (g.scene X).window
      ((hu.plan.run α).passes (g.scene X).lens (tolerance ℓ.K) ℓ.a θ) B.bag) :
    ∃ w : Point → τ → Chime (3*H), ∀ X, ℓ.useful A X →
      Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (w X ∘ α) ∧ B.PriorShows (g.scene X) (w X) := by
  have hh (X) : ∃ x : τ → Chime (3*H), ℓ.useful A X →
      Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (x ∘ α) ∧ B.PriorShows (g.scene X) x := by
    by_cases h : ℓ.useful A X
    · have ht := hA _ h
      obtain ⟨x,hx,hf⟩ := B.prior_display (F := g.scene X) (hu.plan.run α) ht
      exact ⟨x,fun _ => ⟨hu.plan.screen α hx,hf⟩⟩
    exact ⟨fun _ => none,fun he => (h he).elim⟩
  exact Classical.skolem.mp hh


theorem field_season (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hr : RangeOK ℓ C S M)
    (hc : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hw : ∀ X, ℓ.useful A X →
      Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (w X ∘ α) ∧ B.PriorShows (g.scene X) (w X)) :
    (B.fieldAtlas g α ha w ξ).OpenSeason ℓ (ℓ.useful A) C S ε := by
  let F := B.fieldAtlas g α ha w ξ
  have hs (X) (h : ℓ.useful A X) : F.OpenSound ℓ.B X := by
    rw [hu.speed]; exact B.openSound g α ha w ξ (hz _ h.1) (hw X h).2 (hw X h).1
  refine ⟨hc,hs,?_,?_,?_⟩
  · intro X hX Z hZ hn
    exact B.prior_disjoint_seen α (hw X hX).2 (hw Z hZ).2
      (g.scene_far (hz X hX.1) (hz Z hZ.1) hn) g.side
  · intro X hX
    exact (F.works_event (hw X hX).1.chance).trans hu.risk
  intro z h₁ hl h₂
  exact (hs _ h₂).entry h₁ hl hu hr (hw _ h₂).1

end Book
end Mott

