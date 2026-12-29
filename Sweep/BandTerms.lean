module

public import Sweep.BandReturn

/-! # The four-field approximation gains more powers than the Fourier estimates lose -/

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


theorem cap_small : Bound (A.t:ℝ) ((2*A.cap)^2) 68 := by
  have hu : A.k + 1 ≤ A.t^32 := by
    have : 0 < A.t^32 := Nat.pow_pos h.pos
    unfold k
    omega
  have he : Bound (A.t:ℝ) (A.k+1:ℝ) 32 :=
    ⟨by positivity,by exact_mod_cast hu⟩
  exact ((Bound.one zero_le_two h.rtwo).mul (h.boxes_bound.mul he)).raise 2

theorem holder : Bound (A.t:ℝ) (A.fine L * A.H) 189 := by
  have hv := h.long_fee.add (h.fee_bound.add h.side_fee h.rtwo) h.rtwo
  have he : Bound (A.t:ℝ) (Resolvent.room A.Q A.reach:ℝ) 106 :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast h.reach_room⟩
  rw [fine,mul_assoc,mul_assoc (Resolvent.room A.Q A.reach:ℝ),add_mul,add_mul]
  exact h.cap_small.mul (he.mul hv)

theorem offset_factor : Bound (A.t:ℝ) (diffFactor A.reach) 278 := by
  have he : Bound (A.t:ℝ) (width A.reach:ℝ) 35 :=
    ⟨by positivity,by exact_mod_cast close_width h.five h.reach_small⟩
  have hf : Bound (A.t:ℝ) (A.reach:ℝ) 34 := ⟨by positivity,by exact_mod_cast h.reach_small⟩
  exact (he.raise 6).mul (hf.raise 2)

theorem clipped (hm : m+1 ≤ A.t) (hc : reserveCost m β ≤ A.t) :
    Bound (A.t:ℝ) (Real.sqrt (cubeCost m A.radius (gapSize A.t) (blockSize A.t) β) * A.H) 0 := by
  rw [h.cutoff_eq]
  exact Bound.zero (by positivity) (root_power h.five hm h.radius_small hc) _

end Mott.Spatial.Bands.Input
