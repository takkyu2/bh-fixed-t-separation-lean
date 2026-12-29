module

public import Sweep.WindowBill

/-! # The signed off-diagonal contribution vanishes at rate inverse mark count -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


namespace Window

variable {h V X x y : ℝ} {i j k a b c : ℤ}

variable {H L Q m F d : ℕ} {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ} {η Φ Y : ℝ}

open Sweep.Chain TestSet Spray Mott.Wind.Scale


namespace Range
variable (g : Range L H Q m)
include g

theorem pins_pos : 0 < coarse L H := div_pos g.pos g.volume

theorem pins_small : coarse L H ≤ 1/2 := g.order.trans g.retain

theorem gap (ht : u.N ≤ u.n) (hf : F ≤ L^3) (he : η ≤ coarse L H) :
    GapSize u L m F H η (coarse L H) := by
  have hm : (m:ℝ) ≤ (H:ℝ)^2 := g.small.trans (le_self_pow₀ g.one (by decide))
  have hH : (1:ℝ) ≤ H := g.one
  refine ⟨he,g.pins_small,ht,?_,by exact_mod_cast hH,by exact_mod_cast hm,?_,hf⟩
  · have hs := (pow_le_pow_right₀ hH (by decide : 3 ≤ 2400)).trans g.space
    have hi := mul_le_mul_of_nonneg_right g.large (sq_nonneg (H:ℝ))
    have h₁ : (1:ℝ) ≤ (H:ℝ)^2 := one_le_pow₀ hH
    have hv : 16*(H:ℝ)^2+3 ≤ L := by linarith only [hs,hi,h₁]
    exact_mod_cast hv
  rw [coarse,div_mul_cancel₀ _ g.volume.ne']

def sample (α : Type) := uniformPins α g.pins_pos g.pins_small

variable [NeZero L] (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
  (hq : Crowded s Q) (ha : Adequate u L Q m F η)
  (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0)
  (hr : η ≤ coarse L H)
include hb hf hq ha ho hr

theorem signed (j : Axis) (c : Toss ι) :
    |covariance D (g.sample α) (q₃ j)| ≤
      sharedCost L u.W ((flow (q₃ j) univ^2)^2) (baseMass s q₃ (D.run c)^2) / H := by
  have hi := shared_pair D hb hf hq ha g.fits ho hr g.pins_small g.order g.retain
    (hr.trans g.thinning) j c
  exact hi.trans (g.price hq D ho (fourthCost_pos _ _ (sq_nonneg _) (sq_nonneg _)))

end Range

end Window

end Mott.Wind.Resolvent
