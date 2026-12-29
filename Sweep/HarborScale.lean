module

public import Sweep.WharfCompare

/-! # Decay of the error from a fixed local averaging radius as that radius grows -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Patch Spatial Spatial.Bands Viewer
open scoped Fin.NatCast
set_option exponentiation.threshold 250000000000
variable {p C J L M l k h q m j t a R o e : ℕ} {ε δ η c T ξ σ w : ℝ}
variable {Ω : Type} {F : Filter Ω} {f g : Ω → ℕ}


theorem small_positive {p : ℝ → Prop} (h : ∀ᶠ z in 𝓝 0, p z) :
    ∃ z, 0 < z ∧ p z := by
  have hh : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  exact (hh.and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem fee_zero (J : ℕ) :
    Tendsto (fun l => scaleFee J l (stressLimit J)) atTop (𝓝 0) := by
  have he := (scales_sum J).tendsto_atTop_zero.mul_const (stressLimit J)
  simpa only [scaleFee] using he.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))

theorem residueRate_zero (J : ℕ) : Tendsto (residueRate J) atTop (𝓝 0) := by
  unfold residueRate
  simpa using (((broadRate_zero J).const_mul 2).add ((fee_zero J).const_mul 2))

def firstRisk (J l h : ℕ) :=
  (width (9*2^l):ℝ)^3 * (8*stressLimit J / h)

theorem firstRisk_zero (J l : ℕ) : Tendsto (firstRisk J l) atTop (𝓝 0) := by
  have he := (tendsto_const_nhds (x:=8*stressLimit J)).div_atTop tendsto_natCast_atTop_atTop
  unfold firstRisk
  simpa using he.const_mul ((width (9*2^l):ℝ)^3)

theorem short_travel (l h : ℕ) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ h * travel (2^l) h δ < ξ := by
  have he : Continuous (fun δ => h * travel (2^l) h δ) := by unfold travel; fun_prop
  refine small_positive (he.continuousAt.eventually (gt_mem_nhds ?_))
  simpa [travel] using hξ

end Mott.Scene.Trial
