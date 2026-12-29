module

public import Sweep.HarborOuter

/-! # The size of the projected anchor compared to a linearly growing clip -/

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


def remainderCost (J q : ℕ) := 8*stressLimit J + 2*(6*blockSize q*(2*(2+stressLimit J)))

theorem scaled_anchor (J q k : ℕ) (hs : 0 < σ) :
    (8*stressLimit J + 2*anchorRate J k q (σ^2))/cutHeight σ k =
      90*σ + remainderCost J q / cutHeight σ k := by
  have h : 0 < cutHeight σ k := by unfold cutHeight; positivity
  rw [div_eq_iff h.ne',add_mul,div_mul_cancel₀ _ h.ne']
  unfold anchorRate remainderCost cutHeight
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem inner_zero (J l h q : ℕ) (δ : ℝ) (hs : 0 < σ) :
    Tendsto (innerRisk J l h q δ σ) atTop (𝓝 (limitingRisk J l h δ σ)) := by
  let N := (width (Spatial.reach (2^l) h):ℝ)^3
  let e := N * (faceUnit J (stressLimit J) * σ / δ^2)
  have ht := (tendsto_const_nhds (x:=remainderCost J q)).div_atTop (cutHeight_top hs)
  have hh := ((((ht.const_add (90*σ)).const_mul N).add_const e).const_add (firstRisk J l h))
  unfold innerRisk Spatial.risk
  simp_rw [scaled_anchor _ _ _ hs]
  simpa only [limitingRisk,firstRisk,e,N,add_zero] using hh

theorem inner_scale (q : ℕ) (hs : 0 < σ) (hr : limitingRisk J l h δ σ < ε) :
    ∃ k : ℕ, width (Spatial.reach (2^l) h) ≤ 2^k ∧ innerRisk J l h q δ σ k < ε := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  exact ((ht.eventually (eventually_ge_atTop _)).and
    ((inner_zero J l h q δ hs).eventually (gt_mem_nhds hr))).exists

end Mott.Scene.Trial
