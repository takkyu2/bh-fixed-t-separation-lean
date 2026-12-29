module

public import Sweep.HarborScale

/-! # Fixing the local radius, deleted mass, and clipping fraction before the score -/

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


theorem outer_scale (J : ℕ) (hξ : 0 < ξ) :
    ∃ (l h : ℕ) (c ε δ : ℝ), 0 < h ∧ 0 < c ∧ 0 < ε ∧ 0 < δ ∧
      firstRisk J l h < ε ∧
      ∀ L M : ℕ, fineRate J L < ξ/6 → fineRate J M < ξ/6 →
        comparisonRate J l h L M δ c ε < ξ := by
  have h₁ : 0 < ξ/6 := by positivity
  obtain ⟨l,hl⟩ := ((residueRate_zero J).eventually (gt_mem_nhds h₁)).exists
  obtain ⟨c,hc,he⟩ := losses_small (stressLimit J) (2^l) (by positivity : 0 < ξ/24)
  obtain ⟨ε,hε,hc'⟩ := small_positive he
  obtain ⟨h,hh,hh'⟩ := ((eventually_gt_atTop 0).and
    ((firstRisk_zero J l).eventually (gt_mem_nhds hε))).exists
  obtain ⟨δ,hδ,hδ'⟩ := short_travel l h h₁
  refine ⟨l,h,c,ε,δ,hh,hc,hε,hδ,hh',?_⟩
  intro L M hL hM
  unfold comparisonRate
  linarith only [hL,hM,hδ',hc',hl,hξ]

def limitingRisk (J l h : ℕ) (δ σ : ℝ) :=
  firstRisk J l h +
    ((width (Spatial.reach (2^l) h):ℝ)^3 * (90*σ) +
     (width (Spatial.reach (2^l) h):ℝ)^3 * ((faceUnit J (stressLimit J)*σ)/δ^2))

theorem fraction (δ : ℝ) (h₀ : firstRisk J l h < ε) :
    ∃ σ : ℝ, 0 < σ ∧ limitingRisk J l h δ σ < ε := by
  have he : Continuous (limitingRisk J l h δ) := by unfold limitingRisk; fun_prop
  refine small_positive (he.continuousAt.eventually (gt_mem_nhds ?_))
  simpa [limitingRisk] using h₀

def cutHeight (σ : ℝ) (k : ℕ) := σ*↑(2^k:ℕ)

theorem cutHeight_top (hs : 0 < σ) : Tendsto (cutHeight σ) atTop atTop :=
  Tendsto.const_mul_atTop hs (tendsto_natCast_atTop_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)))

def innerRisk (J l h q : ℕ) (δ σ : ℝ) (k : ℕ) :=
  Spatial.risk (2^l) h δ (cutHeight σ k) (stressLimit J)
    (2*anchorRate J k q (σ^2)) (faceUnit J (stressLimit J)*σ)

end Mott.Scene.Trial
