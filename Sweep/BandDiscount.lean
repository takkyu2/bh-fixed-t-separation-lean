module

public import Sweep.BandTerms

/-! # The local contribution is at most the volume divided by the return scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial.Bands.Input
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Scale Patch Sweep.Chain
set_option exponentiation.threshold 131072
variable {L t a b p j m n Q N D : ℕ} {A : Bands} {R β : ℝ}
variable (h : A.Input L D)
include h


theorem rebate (hm : m+1 ≤ A.t) (hc : reserveCost m β ≤ A.t) :
    26 * A.unitBill L m (gapSize A.t) (blockSize A.t) β * A.t ≤ (L:ℝ)^3 := by
  have hc₀ : (512128:ℝ) ≤ A.t := by exact_mod_cast h.large
  have h₂ := Bound.one zero_le_two h.rtwo
  have h₃ := Bound.one (by norm_num : (0:ℝ) ≤ 3) (show 3 ≤ (A.t:ℝ) by linarith)
  have h₄ := Bound.one (by norm_num : (0:ℝ) ≤ 4) (show 4 ≤ (A.t:ℝ) by linarith)
  have h₂₆ := Bound.one (by norm_num : (0:ℝ) ≤ 26) (show 26 ≤ (A.t:ℝ) by linarith)
  have ht := Bound.one (Nat.cast_nonneg A.t) (le_refl (A.t:ℝ))
  have hx := (h₂.mul h.cap_small).mul (h₄.mul (h.clipped hm hc))
  have hy := hx.add (h₂.mul h.holder) h.rtwo
  have he := ((h₂₆.mul (h₃.mul h.offset_factor)).mul hy).mul ht
  have hp : (0:ℝ) < A.H := by rw [h.cutoff_eq]; exact pow_pos h.rpos _
  apply le_of_mul_le_mul_right _ hp
  have hh := (he.weaken (j := 1000) h.rone (by decide)).2.trans_eq h.cutoff_eq.symm
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (L:ℝ)^3))
  unfold unitBill price
  rw [Nat.cast_pow]
  ring

end Mott.Spatial.Bands.Input
