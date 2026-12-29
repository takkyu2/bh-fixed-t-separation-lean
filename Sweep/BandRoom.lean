module

public import Sweep.BandSize

/-! # Fitting the observation, decorrelation and smoothing windows into the torus -/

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


theorem base {i : ℕ} (hi : 1 ≤ i) : A.t ≤ A.t^i :=
  (pow_one _).symm.le.trans (h.bounded hi)

theorem reach_small : A.reach ≤ A.t^34 := by
  have hk : A.k ≤ A.t^32 := Nat.sub_le _ _
  have hm := h.length.trans (h.base (by decide : 1 ≤ 32))
  exact close_sum h.two (close_sum h.two hk hm) (h.one.trans (h.base (by decide)))

theorem long_small : A.long ≤ A.t^6004 := by
  have he : A.H^2 ≤ A.t^2000 := by rw [h.cutoff,← pow_mul]
  exact close_room h.five h.boxes he

theorem reach_room : Resolvent.room A.Q A.reach ≤ A.t^106 :=
  close_room h.five h.boxes h.reach_small

theorem radius_small : A.radius ≤ A.t^6006 :=
  close_sum h.two (close_sum h.two (h.reach_small.trans (h.bounded (by decide))) h.long_small)
    (h.five.trans (h.base (by decide)))

theorem width_small : width A.radius ≤ A.t^6007 := close_width h.five h.radius_small

theorem fits : A.Fits L := by
  refine ⟨h.length.trans ?_,?_,h.steps,?_,h.density.symm ▸ h.mass.pins_pos,
    h.density.symm ▸ h.mass.pins_small,h.width_small.trans (h.room_for (by decide)),
    h.one,h.room_for (by decide),(pow_pos h.rpos 100000).trans_le h.bottom,h.top⟩
  · rw [h.cutoff,← pow_mul]; exact h.base (by decide)
  · rw [h.cutoff]; exact Nat.one_le_pow _ _ h.pos
  rw [h.cutoff,← pow_mul]
  exact (close_width h.five le_rfl).trans (h.room_for (by decide))

theorem gap : A.radius ≤ gapSize A.t :=
  h.radius_small.trans (h.bounded (by decide))

theorem gap_le : width (2 * gapSize A.t + 1) ≤ L := by
  have hu : 2 * gapSize A.t + 1 ≤ A.t^30001 := by
    have := close_width h.five (le_refl (A.t^30000))
    unfold width at this
    exact le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) this
  exact (close_width h.five hu).trans (h.room_for (by decide))

theorem block_pos : 0 < blockSize A.t := Nat.pow_pos h.pos

theorem block_le : 2 * width (3 * blockSize A.t + A.radius) ≤ L := by
  have hb : 3 * blockSize A.t + A.radius ≤ A.t^60001 := by
    rw [show 60001 = 60000+1 from rfl,pow_succ']
    have h' := h.radius_small.trans (h.bounded (by decide : 6006 ≤ 60000))
    exact le_trans (b := 5*A.t^60000) (by unfold blockSize; omega) (Nat.mul_le_mul_right _ h.five)
  refine le_trans ?_ (h.room_for (by decide : 60003 ≤ 100000))
  rw [show 60003 = 60002+1 from rfl,pow_succ']
  exact Nat.mul_le_mul h.two (close_width h.five hb)

theorem block_scale : 6 * (blockSize A.t:ℝ) ≤ A.R := by
  refine le_trans ?_ h.bottom
  have hp : 6 * blockSize A.t ≤ A.t^100000 := by
    refine le_trans ?_ (h.bounded (by decide : 60001 ≤ 100000))
    rw [show 60001 = 60000+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_right _ (le_trans (by decide) h.large)
  exact_mod_cast hp

end Mott.Spatial.Bands.Input
