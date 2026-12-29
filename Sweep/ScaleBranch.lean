module

public import Sweep.ScaleChoice
public import Sweep.LegBranch

/-! # A polylogarithmic loss above the extensive winding scale in the entire fixed clock regime -/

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

set_option maxHeartbeats 1200000 in
theorem scale_branch {s' v G : ℝ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm : MeshSize s' r w m)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q) (hrows : 2*(C+S) ≤ M)
    (hopt : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hj : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hf : Base ℓ g M C S ε) (hr : r ≤ 1)
    (hsr : Short.boosted r ≤ Mott.strength) (hv : 0 < v) (hG : 0 < G)
    (hρ : r = G⁻¹) (hy : beta s' r = v*G) :
    ∃ a : ℕ, ∀ᶠ L : ℕ in atTop, ∀ i, Sweep.I v G i L ≤
      L * (↑(Nat.log 2 L):ℝ)^a := by
  let p : Wind.Scale.Parameters := ⟨H,ℓ.b,g,m,κ,N,M⟩
  have hp := T.mesh.pos
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  obtain ⟨e,a,hp'⟩ := p.ready v
  refine ⟨a,?_⟩
  filter_upwards [hf.growing N hd hp hr,eventually_ge_atTop 3,eventually_ge_atTop (3*H),hp']
    with L hbox hL hH hpaid
  obtain ⟨u,Z,d',hh,hc,hx⟩ := hbox
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) ℓ.width).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hL).ne'⟩
  have hl : 0 < L := by omega
  have h := hpaid _ hc.high
  have hκ := (hc.time_fits h.weeks).trans
    (Nat.pow_le_pow_right (ℓ.resize hh).base_pos hc.short_rings.height)
  have hb := p.route_bounds (Λ := ℓ.resize hh) hc rfl h.outer h.area
  have htime := p.pay (Λ := ℓ.resize hh) hc h.fees h.long
  rw [← p.cost_eq (Λ := ℓ.resize hh) hc e] at htime
  obtain ⟨_,_,_,_,hD,hP,_⟩ := h.area
  have hrm := p.room_enough (Λ := ℓ.resize hh) hc rfl (hD.trans (base_small hc))
  have ht := p.density_le hl (hP.trans (base_small hc))
  have ha : 1 ≤ Scale.threshold Z := by
    have := hc.pos
    unfold Scale.threshold depth
    change 0 < _
    positivity
  intro i
  have h₁ := MeshLaw.probe_limit T E hm hsr hL hκ ⟨ℓ.width,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize ho hh) hext hrows hopt hj (hs.resize hh) (hf.costs hh hc hx) hrm hb
    (p.density_pos Z hl) ht ha le_rfl hv hG hρ hy htime i
  rw [p.cost_eq (Λ := ℓ.resize hh) hc] at h₁
  have h₂ := h₁.trans (p.bill_scale hl (p.net_bound (Λ := ℓ.resize hh) hc hf.grant hf.tiny h))
  have h₃ : p.factor v e Z ≤ (↑(Nat.log 2 L):ℝ)^a :=
    h.final.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (base_log hc)) _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ)^2)
  rw [← mul_assoc,← pow_succ]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

end Mott.Profile
