module

public import Sweep.BandPacket

/-! # Long-wavelength energy per site with all finite-scale costs explicit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial.Bands.Input
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Scale Patch Sweep.Chain
set_option exponentiation.threshold 131072
variable {L t a b p j m n Q N D : ℕ} {A : Bands} {R β : ℝ}
variable {u : Cutoffs} {v X E : ℝ}
variable (h : A.Input L D)
include h


theorem fixed_bound (hv : 0 ≤ v) (u : Cutoffs) :
    A.fixedCost u L (48018 * (3*v*(L:ℝ)^3) / A.R) (48018 * (3*v*(L:ℝ)^3)) * A.t ≤
      boundBase A.Q A.m u v * (L:ℝ)^3 := by
  let x := 48018 * (3*v)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [← mul_assoc (48018:ℝ),fixedCost,boundBase,add_mul,add_mul,add_mul,add_mul,
    mul_assoc (8:ℝ),mul_right_comm (A.rate u),mul_assoc (stimulus A.Q u.J),
    mul_assoc (8:ℝ),one_mul,one_mul]
  have hp := packet_pos (mul_nonneg hx (pow_nonneg (Nat.cast_nonneg L) 3)) L A.Q A.m u
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h.move _ (by positivity)) (by norm_num))
    (mul_le_mul (h.rate_bound u) (packet_side h.mass.side _ _ _ _) hp (stimulus_pos _ _))) h.side

theorem reduction (hv : 0 ≤ v) (hm : m+1 ≤ A.t) (hc : reserveCost m β ≤ A.t)
    (he : E ≤ 1) (hx : X ≤
      A.fixedCost u L (48018 * (3*v*(L:ℝ)^3) / A.R) (48018 * (3*v*(L:ℝ)^3)) +
      26 * A.unitBill L m (gapSize A.t) (blockSize A.t) β + 48018 * E) :
    X / (L:ℝ)^3 * A.t ≤ boundBase A.Q A.m u v + 1 + 48018 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ h.mass.volume]
  refine (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)).trans ?_
  rw [add_mul,add_mul,add_mul,add_mul,one_mul,mul_assoc (48018:ℝ) E]
  have h₀ := (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg A.t)).trans
    ((one_mul _).le.trans h.side)
  exact add_le_add (add_le_add (h.fixed_bound hv u) (h.rebate hm hc))
    (mul_le_mul_of_nonneg_left h₀ (by norm_num))

end Mott.Spatial.Bands.Input
