module

public import Sweep.ScaleRare
public import Sweep.ScaleBill

/-! # The numerical estimates hold for every sufficiently large integer torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Scale
set_option synthInstance.maxSize 512


open Atlas Atlas.Stack Mott.Patch Wind.Resolvent Sweep.Chain
open Schedule (Moderate)
variable {e z u g H L m N M κ : ℕ} {ℓ : Layout H}
set_option exponentiation.threshold 4096

namespace Parameters
variable (p : Parameters)

variable {a : ℕ} {v : ℝ}

structure Ready (v : ℝ) (e a z L : ℕ) : Prop where
  outer : 210*p.g ≤ e
  area : p.fits e z
  fees : p.paid e z
  long : 768 ≤ L
  load : 48000 ≤ (L:ℝ)^12
  fixed : Catalogue.comparison ≤ (L:ℝ)^12
  exp : Real.exp 1 ≤ (L:ℝ)^12
  mesh : ((p.m+1:ℕ):ℝ) ≤ (L:ℝ)^12
  weeks : p.κ+1 ≤ z
  final : p.factor v e z ≤ (z:ℝ)^a

theorem ready (v : ℝ) :
    ∃ e a, ∀ᶠ L in atTop, ∀ z, L^12 ≤ 2^(z^210) → p.Ready v e a z L := by
  obtain ⟨e,he,hf⟩ := p.eventually_fits
  obtain ⟨a,ha⟩ := p.factor_poly v e
  have hh := (p.eventually_paid e).and (hf.and (ha.and (eventually_ge_atTop (p.κ+1))))
  have ht : Tendsto (fun L : ℕ => (L:ℝ)^12) atTop atTop :=
    (tendsto_pow_atTop (by decide : 12 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine ⟨e,a,?_⟩
  filter_upwards [raise_z hh,eventually_ge_atTop 768,ht.eventually (eventually_ge_atTop 48000),
    ht.eventually (eventually_ge_atTop Catalogue.comparison),
    ht.eventually (eventually_ge_atTop (Real.exp 1)),
    ht.eventually (eventually_ge_atTop ((p.m+1:ℕ):ℝ))] with L hL h₁ h₂ h₃ h₄ h₅
  intro z hz
  obtain ⟨hp,hf,ha,hκ⟩ := hL _ hz
  exact ⟨he,hf,hp,h₁,h₂,h₃,h₄,h₅,hκ,(le_abs_self _).trans ha⟩


variable {Λ : Layout p.H} (hc : Climb Λ p.g u z L)
include hc

theorem net_bound {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/1024) (hs : p.Ready v e a z L) :
    MeshLaw.fullFee Λ ε (p.densityRate z L) L p.m (p.density z)
      (p.short z L) (threshold z) ≤ (L:ℝ)^3 := by
  obtain ⟨_,_,_,_,hd,hp,hj⟩ := hs.area
  have hl := base_small hc
  have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
  exact (short_fee hc rfl hs.load hs.fixed hs.exp hs.mesh (hj.trans hl)
    he hu (p.density_pos z hl') (p.density_le hl' (hp.trans hl)) (p.density_ge z hl')
    (p.draw_count hl' (hd.trans hl))).trans (one_le_pow₀ hc.origin)

end Parameters

end Mott.Wind.Scale
