module

public import Sweep.BandObservable
public import Sweep.FoldBranch

/-! # Long-wavelength bound for all large integer boxes of a fixed calendar -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Schedule Marked

set_option exponentiation.threshold 200000

open Wind
variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}


open Wind.Scale


open Spatial

set_option maxHeartbeats 2000000 in
theorem band_branch {s' v G : ℝ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm : MeshSize s' r w m)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q) (hrows : 2*(C+S) ≤ M)
    (hopt : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hj : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hf : Base ℓ g M C S ε) (hr : r ≤ 1)
    (hsr : Short.boosted r ≤ Mott.strength) (hv : 1 ≤ v) (hG : 10^19 ≤ G)
    (hρ : r = G⁻¹) (hy : beta s' r = v*G) :
    ∃ a : ℕ, ∀ᶠ L : ℕ in atTop, ∀ H₀ : ℕ, (Nat.log 2 L)^(a+2) ≤ H₀ → H₀^2400 ≤ L →
      ∀ t₀ : ℕ, (Nat.log 2 L)^a ≤ t₀ → t₀^1000 ≤ H₀ →
      ∀ s₀ : ℝ, (t₀:ℝ)^100000 ≤ s₀ → s₀ ≤ L →
      ∀ K ≥ L^3, ∀ᶠ n in atTop,
        MeshLaw.lowMesh T E L K n (Resolvent.Window.coarse L H₀) s₀ / (L:ℝ)^3 * t₀ ≤
          (Nat.log 2 L:ℝ)^a := by
  let p : Wind.Scale.Parameters := ⟨H,ℓ.b,g,m,κ,N,M⟩
  have hp := T.mesh.pos
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  have hG' : 0 < G := by linarith
  obtain ⟨e,a,hp'⟩ := p.ready_fourth v 1
  obtain ⟨a',he'⟩ := p.band_poly v (v*G) e
  refine ⟨a',?_⟩
  filter_upwards [hf.growing N hd hp hr,eventually_ge_atTop 3,eventually_ge_atTop (3*H),hp',Mott.large_eventually m (((m+1:ℕ):ℝ)*w),
    raise_z he',eventually_ge_atTop (2^4096:ℕ)]
    with L hbox hL hH hpaid hvol herror hlog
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
  intro H₀ hrate hroom t₀ hlow hhigh s₀ hsmall hlarge K hK
  have hk : 2 ≤ K := by have := Nat.pow_le_pow_left hL 3; omega
  let : NeZero K := ⟨by omega⟩
  have hQ := p.traffic_eq (Λ := ℓ.resize hh) hc e
  have hw := htime.usual.size.2.1
  obtain ⟨hi,h₀,hm₀,hc₀,he₀⟩ := p.select_band (zero_le_one.trans hv)
    (Nat.le_log_of_pow_le (by decide) hlog) (herror _ hc.high) (base_log hc) hw
      hrate hroom hlow hhigh hsmall hlarge
  have h₁ := MeshLaw.band_limit (A := p.bands e Z L H₀ t₀ s₀) T E hm hsr hL hκ ⟨ℓ.width,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize ho hh) hext hrows hopt hj (hs.resize hh) (hf.costs hh hc hx) hrm hb
    ht htime hi.fits hQ.symm h₀ hi.gap hvol hi.block_pos hi.gap_le hi.block_le hi.block_scale
    ha le_rfl hK hk hv hG' hρ hy
  filter_upwards [h₁] with n hn
  have heq := MeshLaw.lowMesh_eq T E hK hk hL n (by linarith only [hm.lower]) hi.fits
  change MeshLaw.lowMesh T E L K n (Resolvent.Window.coarse L H₀) s₀ = _ at heq
  rw [heq]
  exact (hi.reduction (zero_le_one.trans hv) hm₀ hc₀
    (p.controlled_defect (Λ := ℓ.resize hh) hc hf.grant hf.tiny h) hn).trans he₀

end Mott.Profile
