module

public import Sweep.DeckChart

/-! # A majority of local representatives with a common lifted gauge -/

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

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin ((κ+1)*p)} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

variable {A : Deck B N M l₀}

def votesOn (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) :=
  univ.filter fun i : Samples ℓ => (B.BlockSite A.weeks A.band (sample ℓ s i) ∧
    D.placed A.label A.band (A.row,0) (D.tagAt A.weeks A.band (sample ℓ s i))) ∧
    around (ℓ.B/16) s (sample ℓ s i)

def readingOn (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) (i : Samples ℓ) (ω : Test B) :=
  (D.repin ω).stripValue A.weeks A.band A.label A.row (sample ℓ s i) -
    chartJump (ℓ.B/16) D.axis s (sample ℓ s i)

variable {e e' : Samples ℓ}

theorem row_readingAt_lift (he : e ∈ D.votesOn A ℓ s) (hs : cushioned (2+ℓ.B/16) δ s)
    (hl : 2*(ℓ.B/16) < L) (hL : 4 < L) (ω : Test B) :
    D.readingOn A ℓ s e ω - gauge D.axis δ s =
      D.stationOn A δ (A.row,0) (D.tagAt A.weeks A.band (sample ℓ s e)) ω := by
  obtain ⟨hu,ha⟩ := (mem_filter.mp he).2
  have hm := ha.lift (hs.mono (by omega))
  have hh : cushioned 2 δ (sample ℓ s e) := by
    intro j
    have := hs j; have h' := hm j
    unfold coords at h'
    omega
  rw [readingOn,chartJump_sub hm hl,stationOn]
  rw [← show (D.repin ω).stripValue A.weeks A.band A.label A.row (sample ℓ s e) -
    gauge D.axis δ (sample ℓ s e) = (D.repin ω).rowVoltage A.label A.band δ (A.row,0)
      (D.tagAt A.weeks A.band (sample ℓ s e)) from
        (D.repin ω).site_voltage A.order hu.1 hh hL A.row]
  ring

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {J : Point → Prop}

omit [Fintype τ] in
theorem row_votes_many (hz : ℓ.zoned L)
    (hp : D.examined A g δ w ℓ J)
    (hx : Safe H (8*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ J X) (coords (s-δ))) :
    Fintype.card (Samples ℓ) < 2 * (D.votesOn A ℓ s).card := by
  let F := B.stageAt A.weeks A.band A.label D.aligned g δ w (Lane.next κ (Mott.turn D.π))
  let x := coords (s-δ)
  have hr := ℓ.room
  have hg := ℓ.gap
  have hq := quiet_bound (F := F) (by omega : 8*ℓ.B ≤ H) g.side
    (fun X h => (hp.fit X h).sparse) hx
  let f : Samples ℓ → Point := fun i j => x j + i.val
  have hi : Function.Injective f := fun i j he => Fin.ext (Nat.add_left_cancel (congrFun he 0))
  have hn (i : Samples ℓ) : Near (ℓ.B/16) x (f i) := by
    intro j; unfold f; omega
  let P : Finset (Port ((κ+1)*p) N M) := {Lane.initial κ N M D.root}
  have hs : (univ \ D.votesOn A ℓ s).image f ⊆ (ball (8*ℓ.B) x).filter (F.dark P D.c A.row) := by
    intro y hy
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
    have hy := (hn i).mono (by omega : ℓ.B/16 ≤ 8*ℓ.B)
    have hk := hx _ hy
    have hz' := hz _ hk.1
    have he : sample ℓ s i = wrap L (f i)+δ := by
      rw [show wrap L (f i) = wrap L x + wrap L (fun _ => i.val) from wrap_plus _ _,
        show wrap L x = s-δ from wrap_coords _,add_right_comm,sub_add_cancel]
      rfl
    refine mem_filter.mpr ⟨mem_ball.mpr hy,fun h => (mem_sdiff.mp hi').2 ?_⟩
    apply mem_filter.mpr
    rw [he]
    refine ⟨mem_univ _,⟨(hp.shows _ hk).1 _ (local_window hz'),?_⟩,?_⟩
    · exact (D.present_iff A.order.full (A.row,0) A.band
        (B.localName A.weeks D.π A.band (wrap L (f i)+δ))).mpr h
    apply close_around (δ := δ)
    rw [add_sub_cancel_right,coords_wrap (fun j => by have := hz'.inner g.side j; omega)]
    exact hn i
  have hl := (card_le_card hs).trans hq
  rw [card_image_of_injective _ hi,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hl
  rw [Fintype.card_fin]
  omega

end Mott.Wind.Signal

