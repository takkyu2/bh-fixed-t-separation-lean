module

public import Sweep.TileClosed

/-! # Polylogarithmic routing scales independent of the capacity and the time mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Schedule Marked

set_option exponentiation.threshold 2500000

open Wind
variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}


open Wind.Scale


open Spatial

set_option maxHeartbeats 2000000 in
theorem tile_branch {s' v : ℝ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm : MeshSize s' r w m)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q) (hrows : 2*(C+S) ≤ M)
    (hopt : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hj : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hf : Base ℓ g M C S ε) (hr : r ≤ 1)
    (hsr : Short.boosted r ≤ Mott.strength) (hv : 1 ≤ v) :
    ∃ a : ℕ, ∀ᶠ L : ℕ in atTop, ∀ H₀ : ℕ, (Nat.log 2 L)^(a+2) ≤ H₀ → H₀^2400 ≤ L →
      ∀ t₀ : ℕ, (Nat.log 2 L)^a ≤ t₀ → t₀^1000 ≤ H₀ →
      ∀ (_hL : 3 ≤ L), ∀ [NeZero L], ∃ A : Bands, ∃ hi : A.Input L H₀, A.t = t₀ ∧
        ∀ (K : ℕ) [NeZero K] (hk : 2 ≤ K) (hK : L^3 ≤ K), ∀ᶠ n in atTop,
          (Scene.law T.mesh.pos.le (show 0 ≤ w by linarith only [hm.lower])
            hi.fits.small hi.fits.upper (E.book T.blocks.calendar) hk _hL hK n).eval
            (fun a => a.book.breakdown A.Q A.m A.r) ≤ 1 := by
  let p : Wind.Scale.Parameters := ⟨H,ℓ.b,g,m,κ,N,M⟩
  have hp := T.mesh.pos
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  obtain ⟨e,a,hp'⟩ := p.ready_fourth v 1
  obtain ⟨a',he'⟩ := p.band_poly v 0 e
  refine ⟨a',?_⟩
  filter_upwards [hf.growing N hd hp hr,eventually_ge_atTop 3,eventually_ge_atTop (3*H),hp',
    raise_z he',eventually_ge_atTop (2^4096:ℕ)]
    with L hbox hL hH hpaid herror hlog
  obtain ⟨u,Z,d',hh,hc,hx⟩ := hbox
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) ℓ.width).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hL).ne'⟩
  have hl : 0 < L := by omega
  have h := hpaid _ hc.high
  have hκ := (hc.time_fits h.weeks).trans
    (Nat.pow_le_pow_right (ℓ.resize hh).base_pos hc.short_rings.height)
  have hb := p.gate_bounds (Λ := ℓ.resize hh) hc rfl h.outer h.area h.fees
  have htime := p.adequate (Λ := ℓ.resize hh) hc h.fees h.long (by linarith only [h.load])

  have hrm := p.new_room (Λ := ℓ.resize hh) hc rfl h.fees
  have ht := p.rare (Λ := ℓ.resize hh) hc hf.grant hf.tiny h.fees
  have ha : 1 ≤ Scale.threshold Z := by
    have := hc.pos
    unfold Scale.threshold depth
    change 0 < _
    positivity
  intro H₀ hrate hroom t₀ hlow hhigh _hL inst
  have hsmall : (t₀:ℝ)^100000 ≤ L := by
    have h₁ := Nat.pow_le_pow_left hhigh 2400
    rw [← pow_mul] at h₁
    exact_mod_cast (Nat.pow_le_pow_right (lt_of_lt_of_le
      (pow_pos (Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ L by omega)) _) hlow)
      (by decide : 100000 ≤ 1000*2400)).trans (h₁.trans hroom)
  have hQ := p.traffic_eq (Λ := ℓ.resize hh) hc e
  have hw := htime.usual.size.2.1
  obtain ⟨hi,h₀,_,_,_⟩ := p.select_band (zero_le_one.trans hv)
    (Nat.le_log_of_pow_le (by decide) hlog) (herror _ hc.high) (base_log hc) hw
      hrate hroom hlow hhigh hsmall le_rfl
  refine ⟨_,hi,rfl,?_⟩
  intro K instK hk hK
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop m] with n hn hn'
  have h₁ := MeshLaw.tile_closed (A := p.bands e Z L H₀ t₀ L) T E hm hsr hL hκ
    ⟨ℓ.width,hH⟩ (zone_of_size rfl hc.short) (outlook_resize ho hh) hext hrows hopt hj
    (hs.resize hh) (hf.costs hh hc hx) hrm hb ht htime hi.fits hQ.symm h₀ ha le_rfl hK hk
    (n := n) (by omega) hn' T.mesh.pos.le (by linarith only [hm.lower])
  exact h₁.trans (p.controlled_defect (Λ := ℓ.resize hh) hc hf.grant hf.tiny h)

end Mott.Profile
