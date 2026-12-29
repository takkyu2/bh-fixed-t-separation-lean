module

public import Sweep.DeckRow

/-! # A relative voltage formula throughout the interior chart -/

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

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {J : Point → Prop}

structure examined (A : Deck B N M l₀) (g : Garden H L) (δ : Site L)
    (w : Point → τ → Chime (3*H)) (ℓ : Layout H) (J : Point → Prop) : Prop where
  fit : ∀ X, X ∈ ℓ.blocks ∧ J X →
    (B.stageAt A.weeks A.band A.label D.aligned g δ w (Lane.next κ (Mott.turn D.π))).OpenRow
      ℓ.B ℓ.K ℓ.a {Lane.initial κ N M D.root} D.c A.row X
  shows : ∀ X, X ∈ ℓ.blocks ∧ J X → B.BlockShows A.weeks A.band (sceneAt g δ X) (w X)

theorem row_chart_rep (hz : ℓ.zoned L)
    (hp : D.examined A g δ w ℓ J)
    (hx : Safe H (8*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ J X) x)
    (hy : Near (ℓ.B/3) x y) (hs : separation s (wrap L x+δ) ≤ 3*H)
    (hk : D.placed A.label A.band (A.row,0) (D.tagAt A.weeks A.band (wrap L x+δ))) (hk' : D.placed A.label A.band (A.row,0) (D.tagAt A.weeks A.band (wrap L y+δ))) :
    D.familyOn A H ℓ.B s (fare ℓ)
      (D.stationOn A δ (A.row,0) (D.tagAt A.weeks A.band (wrap L x+δ)))
      (D.stationOn A δ (A.row,0) (D.tagAt A.weeks A.band (wrap L y+δ))) := by
  let F := B.stageAt A.weeks A.band A.label D.aligned g δ w (Lane.next κ (Mott.turn D.π))
  let X := parent H x
  have ht := hp.fit X hx.center
  have hg := ℓ.gap
  have hv' := ℓ.speed
  obtain ⟨u,hu,hux⟩ := venue_at ((mem_tiles g.side).mpr
    (rfl : parent H x = X)) ht.sound.pad
  obtain ⟨v,hvy,hv⟩ := venue_near hu (X := X) (y := y) (R := ℓ.B/3) (by rwa [hux]) (by omega)
  have hm (w) (hw : separation u w ≤ 8*ℓ.B) : Near (8*ℓ.B) x (venue H X w) :=
    hux ▸ Interior_near (X := X) hu hw (by omega)
  let P : Finset (Port ((κ+1)*p) N M) := {Lane.initial κ N M D.root}
  let W := (ball (8*ℓ.B) x).filter (F.dark P D.c A.row)
  let V := univ.filter fun w => venue H X w ∈ W
  have hc : V.card+2 ≤ tolerance ℓ.K := by
    have hq : V.card ≤ W.card :=
      card_le_card_of_injOn (venue H X) (fun _ h' => (mem_filter.mp h').2) (venue_inj H X).injOn
    have hh : W.card ≤ 27*ℓ.K :=
      quiet_bound (by omega) g.side (fun X h => (hp.fit X h).sparse) hx
    unfold tolerance
    omega
  have hℓ (w) (hw : separation u w ≤ 8*ℓ.B) :
      w ∈ V ↔ ¬D.placed A.label A.band (A.row,0) (F.seats X w) := by
    simp only [V,W,mem_filter,mem_univ,true_and,mem_ball,hm w hw]
    have hn : (Lane.view (F.seats X w)).1 = A.band :=
      congrArg Prod.fst (Lane.view_join A.band (B.localName A.weeks D.π A.band (wrap L (venue H X w)+δ)))
    rw [D.placed_iff A.order.full hn]
    rfl
  have hf := D.seat_in_strip (α := A.label) (hz _ hx.center.1) (by omega) (hp.shows X hx.center) u
    (s := s) (by rw [local_loc,hux]; exact hs)
  have he (v : Site (3*H)) : F.seats X v = D.tagAt A.weeks A.band (wrap L (venue H X v)+δ) := rfl
  have h₁ : D.placed A.label A.band (A.row,0) (F.seats X u) := by rw [he,hux]; exact hk
  have h₂ : D.placed A.label A.band (A.row,0) (F.seats X v) := by rw [he,hvy]; exact hk'
  have hh := D.row_detour_rep (A := A) ht.sound.view F.clock hf (ht.sound.speed A.row) ht.test
    (hu.mono (by omega)) (q := v) (by omega) h₁ h₂ hc hℓ
  change D.familyOn A H ℓ.B s (fare ℓ)
    (D.stationOn A δ (A.row,0) (F.seats X u)) (D.stationOn A δ (A.row,0) (F.seats X v)) at hh
  rwa [he,he,hux,hvy] at hh

end Mott.Wind.Signal

