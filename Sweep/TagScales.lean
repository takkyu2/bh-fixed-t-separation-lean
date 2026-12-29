module

public import Sweep.TagContinuumTime

/-! # Choosing two fixed radii, then a common tail of the volume sequence -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch
variable {R L k n m d K : ℕ} [NeZero L] {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site (width R)) k}

open Catalogue
variable {h' ε : ℝ}

theorem sized_tail (m : ℕ) (β : ℝ) (he : 0 < ε) :
    ∀ᶠ L in atTop, sized L m β ε := by
  have hv : Tendsto rootVol atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)))
  have ht := (Real.tendsto_sqrt_atTop.comp hv).const_div_atTop
    (Weighted.slopeCost (comparisonScale m β))
  filter_upwards [large_eventually m β,ht.eventually (gt_mem_nhds he)] with L hl hu
  exact ⟨rootVol L,√(rootVol L),hl,rootVol_sq _,Real.sqrt_pos.2 (zero_lt_one.trans_le hl.1),
    Real.sq_sqrt (zero_le_one.trans hl.1), le_of_lt hu⟩

theorem radius_decay :
    Tendsto (fun d : ℕ => Real.exp (-(d:ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem choose_radii (m k : ℕ) (r β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ d R : ℕ, ∃ ε : ℝ, 0 < ε ∧ d ≤ R ∧ Real.exp (-(R:ℝ)) ≤ ε ∧
      tiltFactor m β * Real.exp (-(R:ℝ)) ≤ ε ∧ 2 * budget k m d r β ε < η := by
  have h₁ : Tendsto (fun d => 2 * budget k m d r β 0) atTop (𝓝 0) := by
    simpa only [budget,zero_mul,add_zero,mul_zero] using
      (((radius_decay.mul_const (compareCost m β)).const_mul
        (Real.exp (β*k) * allowance k r β)).const_mul 2)
  obtain ⟨d,hd⟩ := (h₁.eventually (gt_mem_nhds hη)).exists
  have h₂ : Tendsto (fun l : ℕ => 2 * budget k m d r β (Real.exp (-(l:ℝ)))) atTop
      (𝓝 (2 * budget k m d r β 0)) :=
    (((tendsto_const_nhds.add (radius_decay.mul_const (localCost m d k + k))).const_mul
      (Real.exp (β*k) * allowance k r β)).const_mul 2)
  obtain ⟨l,hl⟩ := (h₂.eventually (gt_mem_nhds hd)).exists
  have hh := Real.exp_pos (-(l:ℝ))
  have h₃ : Tendsto (fun R : ℕ => tiltFactor m β * Real.exp (-(R:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using radius_decay.const_mul (tiltFactor m β)
  obtain ⟨R,hR,ha,hb⟩ := ((eventually_ge_atTop d).and
    ((radius_decay.eventually (gt_mem_nhds hh)).and (h₃.eventually (gt_mem_nhds hh)))).exists
  exact ⟨d,R,_,hh,hR,le_of_lt ha,le_of_lt hb,hl⟩

end Mott.Tags

