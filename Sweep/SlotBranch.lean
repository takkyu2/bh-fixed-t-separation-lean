module

public import Sweep.SlotScale
public import Sweep.CurrentStock
public import Sweep.LegBranch

/-! # Short physical cycles for every choice of a mesoscopic marking rate -/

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

set_option maxHeartbeats 2000000 in
theorem short_branch {s' v G : ℝ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm : MeshSize s' r w m)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q) (hrows : 2*(C+S) ≤ M)
    (hopt : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hj : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hf : Base ℓ g M C S ε) (hr : r ≤ 1)
    (hsr : Short.boosted r ≤ Mott.strength) (hv : 1 ≤ v) (hG : 10^19 ≤ G)
    (hρ : r = G⁻¹) (hy : beta s' r = v*G) :
    ∃ b : ℕ, ∀ᶠ L : ℕ in atTop, ∀ H₀ : ℕ, 1 ≤ H₀ → 16*H₀^2+3 ≤ L →
      (Nat.log 2 L)^b ≤ H₀ → ∀ ρ : ℝ, 0 ≤ ρ → ρ * (Nat.log 2 L:ℝ)^b * H₀ ≤ 1/2 →
      ∀ i, (Sweep.I v G i L - Sweep.macroI v G ρ i L) / L * H₀ ≤ (Nat.log 2 L:ℝ)^b := by
  let p : Wind.Scale.Parameters := ⟨H,ℓ.b,g,m,κ,N,M⟩
  have hp := T.mesh.pos
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  have hG' : 0 < G := by linarith
  obtain ⟨e,_,hp'⟩ := p.ready_fourth v 0
  obtain ⟨b',hb'⟩ := p.short_poly v e
  refine ⟨b',?_⟩
  filter_upwards [hf.growing N hd hp hr,eventually_ge_atTop 3,eventually_ge_atTop (3*H),hp',raise_z hb']
    with L hbox hL hH hpaid hg'
  obtain ⟨u,Z,d',hh,hc,hx⟩ := hbox
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) ℓ.width).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hL).ne'⟩
  have hl : 0 < L := by omega
  have h := hpaid _ hc.high
  have hκ := (hc.time_fits h.weeks).trans
    (Nat.pow_le_pow_right (ℓ.resize hh).base_pos hc.short_rings.height)
  have hb := p.gate_bounds (Λ := ℓ.resize hh) hc rfl h.outer h.area h.fees
  have htime := p.adequate (Λ := ℓ.resize hh) hc h.fees h.long (by linarith only [h.load])
  rw [← p.traffic_eq (Λ := ℓ.resize hh) hc e] at htime
  have hrm := p.new_room (Λ := ℓ.resize hh) hc rfl h.fees
  have ht := p.rare (Λ := ℓ.resize hh) hc hf.grant hf.tiny h.fees
  have ha : 1 ≤ Scale.threshold Z := by
    have := hc.pos
    unfold Scale.threshold depth
    change 0 < _
    positivity
  intro H₀ hh₀ hspan hcut ρ hρ₀ hcut' i
  obtain ⟨h₀,h₂,h₃⟩ := p.short_size (zero_le_one.trans hv) (hg' _ hc.high) (base_log hc)
  have hgap := p.short_gap hh₀ hspan (h₀.trans hcut) (h₂.trans hcut)
  have he : ρ*(L:ℝ)^3*p.repair e Z*Resolvent.Window.coarse L H₀ ≤ 1/2 := by
    rw [Resolvent.Window.coarse,show ρ*(L:ℝ)^3*p.repair e Z*((H₀:ℝ)/(L:ℝ)^3) =
      ρ*p.repair e Z*H₀ by field_simp]
    refine le_trans ?_ hcut'
    gcongr
    exact_mod_cast h₀
  have h₁ := MeshLaw.below_limit T E hm hsr hL hκ ⟨ℓ.width,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize ho hh) hext hrows hopt hj (hs.resize hh) (hf.costs hh hc hx) hrm hb
    ht htime hgap he ha le_rfl hv hG' hρ hy i
  exact (short_factor hl hh₀ hspan
    (p.controlled_defect (Λ := ℓ.resize hh) hc hf.grant hf.tiny h) h₁).trans h₃

end Mott.Profile
