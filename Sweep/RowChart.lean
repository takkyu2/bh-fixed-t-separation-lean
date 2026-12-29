module

public import Sweep.RowVoltage

/-! # A local comparison of voltages in the translated chart -/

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

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {A : Point → Prop}

omit [Fintype τ] in
theorem seat_in_strip (hz : Zone H L X) (hg : 2 ≤ H)
    (hw : B.BlockShows E b (sceneAt g δ X) (w X))
    (u : Site (3*H)) (hs : separation s ((sceneAt g δ X).loc u) ≤ 3*H)
    (v : Site (3*H)) (hv : Interior v 2) :
    D.nearbyLabel E b H δ s ((B.stageAt E b α D.aligned g δ w (Lane.next κ (Mott.turn D.π))).seats X v) := by
  change D.nearbyLabel E b H δ s (D.tagAt E b (wrap L (venue H X v)+δ))
  rw [← local_loc g]
  refine ⟨(sceneAt g δ X).loc v,hw.1 _ ((sceneAt g δ X).at_window (hv.mono (by omega))),
    (gauge_flat hz _ _ _).mono hg,rfl,?_⟩
  have hn : Near (3*H) (venue H X u) (venue H X v) := by
    intro j; unfold venue; omega
  have hh : around (3*H) ((sceneAt g δ X).loc u) ((sceneAt g δ X).loc v) :=
    close_around (δ := δ) (by rw [local_flat hz,local_flat hz]; exact hn)
  have he := (sep_triangle _ _ _).trans (Nat.add_le_add hs hh.length)
  omega

theorem in_row_chart (hi₀ : i₀ ≠ 0) (ho : StripOrder B E α) (hz : ℓ.zoned L)
    (hp : B.Guarded E b α D.aligned g δ w ℓ D.root D.c A)
    (hx : Safe H (8*ℓ.B) (intact ℓ A) x)
    (hy : Near (ℓ.B/3) x y) (hs : separation s (wrap L x+δ) ≤ 3*H)
    (hk : D.placed α b (i₀,0) (D.tagAt E b (wrap L x+δ))) (hk' : D.placed α b (i₀,0) (D.tagAt E b (wrap L y+δ))) :
    (D.rowVoltage α b δ (i₀,0) (D.tagAt E b (wrap L x+δ)) - D.rowVoltage α b δ (i₀,0) (D.tagAt E b (wrap L y+δ)))^2 ≤
      travelCost ℓ.B ℓ.a * D.localBill b H s := by
  let F := B.stageAt E b α D.aligned g δ w (Lane.next κ (Mott.turn D.π))
  let X := parent H x
  have ht := hp.fit X hx.center i₀ hi₀
  have hg := ℓ.gap
  have hv' := ℓ.speed
  obtain ⟨u,hu,hux⟩ := venue_at ((mem_tiles g.side).mpr
    (rfl : parent H x = X)) ht.sound.pad
  obtain ⟨v,hvy,hv⟩ := venue_near hu (X := X) (y := y) (R := ℓ.B/3) (by rwa [hux]) (by omega)
  have hm (w) (hw : separation u w ≤ 8*ℓ.B) : Near (8*ℓ.B) x (venue H X w) :=
    hux ▸ Interior_near (X := X) hu hw (by omega)
  let P : Finset (Port ((κ+1)*p) N M) := {Lane.initial κ N M D.root}
  let W := (ball (8*ℓ.B) x).filter (F.dark P D.c i₀)
  let V := univ.filter fun w => venue H X w ∈ W
  have hc : V.card+2 ≤ tolerance ℓ.K := by
    have hq : V.card ≤ W.card :=
      card_le_card_of_injOn (venue H X) (fun _ h' => (mem_filter.mp h').2) (venue_inj H X).injOn
    have hh : W.card ≤ 27*ℓ.K :=
      quiet_bound (by omega) g.side (fun X h => (hp.fit X h i₀ hi₀).sparse) hx
    unfold tolerance
    omega
  have hℓ (w) (hw : separation u w ≤ 8*ℓ.B) :
      w ∈ V ↔ ¬D.placed α b (i₀,0) (F.seats X w) := by
    simp only [V,W,mem_filter,mem_univ,true_and,mem_ball,hm w hw]
    have hn : (Lane.view (F.seats X w)).1 = b :=
      congrArg Prod.fst (Lane.view_join b (B.localName E D.π b (wrap L (venue H X w)+δ)))
    rw [D.placed_iff ho.full hn]
    rfl
  have hf := D.seat_in_strip (α := α) (hz _ hx.center.1) (by omega) (hp.shows X hx.center) u
    (s := s) (by rw [local_loc,hux]; exact hs)
  have he (v : Site (3*H)) : F.seats X v = D.tagAt E b (wrap L (venue H X v)+δ) := rfl
  have h₁ : D.placed α b (i₀,0) (F.seats X u) := by rw [he,hux]; exact hk
  have h₂ : D.placed α b (i₀,0) (F.seats X v) := by rw [he,hvy]; exact hk'
  have hh := D.bypass ho ht.sound.view F.clock hf (ht.sound.speed i₀) ht.test
    (hu.mono (by omega)) (q := v) (by omega) h₁ h₂ hc hℓ
  change (D.rowVoltage α b δ (i₀,0) (F.seats X u) - D.rowVoltage α b δ (i₀,0) (F.seats X v))^2 ≤ _ at hh
  rwa [he,he,hux,hvy] at hh

end Mott.Wind.Signal

