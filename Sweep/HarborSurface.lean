module

public import Sweep.HarborInner

/-! # The two finite-size terms vanish without relating the side lengths -/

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


theorem discount_zero (J : ℕ) : Tendsto (discountRate J) atTop (𝓝 0) :=
  (tendsto_const_nhds (x:=workLimit J + stressLimit J)).div_atTop tendsto_natCast_atTop_atTop

theorem surface_zero (J k : ℕ) (σ : ℝ) (hf : Tendsto f F atTop) (hg : Tendsto g F atTop) :
    Tendsto (fun x => surfaceRate J k (f x) (g x) (cutHeight σ k)) F
      (𝓝 (faceUnit J (stressLimit J)*σ)) := by
  have he : faceUnit J (stressLimit J)*cutHeight σ k/↑(2^k:ℕ) =
      faceUnit J (stressLimit J)*σ := by
    rw [cutHeight,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  have ht := ((discount_zero J).comp hf).add ((discount_zero J).comp hg)
  unfold surfaceRate
  simp_rw [he]
  simpa only [Function.comp_def,add_zero,mul_zero] using
    ((ht.const_mul (2*cutHeight σ k)).const_add (faceUnit J (stressLimit J)*σ))

theorem risk_zero (J k l h q : ℕ) (δ σ : ℝ) (hf : Tendsto f F atTop) (hg : Tendsto g F atTop) :
    Tendsto (fun x => comparisonRisk J k l h q (f x) (g x) δ (cutHeight σ k) (σ^2)) F
      (𝓝 (innerRisk J l h q δ σ k)) := by
  let r := Spatial.risk (2^l) h δ (cutHeight σ k) (stressLimit J)
    (2*anchorRate J k q (σ^2))
  have he : Continuous r := by unfold r Spatial.risk; fun_prop
  exact he.continuousAt.tendsto.comp (surface_zero J k σ hf hg)

theorem badRate_zero : Tendsto badRate atTop (𝓝 0) :=
  (tendsto_const_nhds (x:=(5:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop)

theorem transfer_zero : Tendsto (fun e : ℕ => 8/(e:ℝ)^1000) atTop (𝓝 0) :=
  (tendsto_const_nhds (x:=(8:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop)

end Mott.Scene.Trial
