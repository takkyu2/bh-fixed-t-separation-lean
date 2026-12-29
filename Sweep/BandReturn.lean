module

public import Sweep.BandRoot

/-! # Return and approximation costs after multiplication by the escape distance -/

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


theorem boxes_bound : Bound (A.t:ℝ) (A.Q:ℝ) 1 :=
  Bound.one (Nat.cast_nonneg _) (Nat.cast_le.mpr h.boxes)

theorem cutoff_eq : (A.H:ℝ) = (A.t:ℝ)^1000 := by rw [h.cutoff,Nat.cast_pow]

theorem fee_bound : Bound (A.t:ℝ) (returnFee L A.Q A.N A.H A.r * A.H) 13 := by
  have h₀ := Bound.zero zero_le_one le_rfl (A.t:ℝ)
  have h₁ := Bound.one (by norm_num : (0:ℝ) ≤ 80)
    (show (80:ℝ) ≤ A.t by exact_mod_cast (le_trans (by decide : 80 ≤ 512128) h.large))
  have h₂ := Bound.one (by norm_num : (0:ℝ) ≤ 512128)
    (show (512128:ℝ) ≤ A.t by exact_mod_cast h.large)
  have h₃ := h.boxes_bound
  have h₄ := Bound.one (Nat.cast_nonneg A.N) ((Nat.cast_le (α := ℝ)).mpr h.depth)
  have h₅ := h₂.mul (h₃.raise 3)
  have he : Bound (A.t:ℝ) (entranceCost A.Q) 10 := ((h₁.mul h₃).raise 3).mul h₅
  have hu := (he.mul (h₄.add h₀ h.rtwo)).add h₅ h.rtwo
  have ht : (0:ℝ) < A.H := h.cutoff_eq.symm ▸ pow_pos h.rpos 1000
  have hr : (A.H:ℝ) ≤ A.r * (L:ℝ)^3 := by
    rw [h.density,Window.coarse,div_mul_cancel₀ _ h.mass.volume.ne']
    exact_mod_cast h.count
  have hp := h.fits.small
  refine ⟨mul_nonneg (returnFee_nonneg _ _ _ _ h.fits.small.le) ht.le,le_trans ?_ hu.2⟩
  rw [returnFee,add_mul,mul_right_comm _ _ (A.H:ℝ),div_mul_cancel₀ _ ht.ne']
  refine add_le_add le_rfl ?_
  rw [div_div,mul_comm ((L:ℝ)^3) A.r]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq
    (div_mul_cancel₀ _ (ht.trans_le hr).ne')

theorem long_fee : Bound (A.t:ℝ) ((A.long:ℝ)*A.r*A.H) 0 := by
  have hl : (A.long:ℝ) ≤ L := by exact_mod_cast h.long_small.trans (h.room_for (by decide))
  have hd : (D:ℝ) ≤ L := (le_self_pow₀ h.mass.one (by decide : 2400 ≠ 0)).trans h.mass.space
  have hh := ((Nat.cast_le (α := ℝ)).mpr h.count).trans hd
  have hr := h.fits.small
  refine Bound.zero (by positivity) ?_ _
  rw [h.density,Window.coarse,← mul_div_assoc,div_mul_eq_mul_div,div_le_one h.mass.volume]
  rw [pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul hl hd (by positivity) (by positivity)) hh (by positivity) (by positivity)

theorem side_fee : Bound (A.t:ℝ) (1/(L:ℝ)*A.H) 0 := by
  have hd : (D:ℝ) ≤ L := (le_self_pow₀ h.mass.one (by decide : 2400 ≠ 0)).trans h.mass.space
  refine Bound.zero (by positivity) ?_ _
  rw [div_mul_eq_mul_div,one_mul,div_le_one (zero_lt_one.trans_le h.mass.side)]
  exact (Nat.cast_le.mpr h.count).trans hd

end Mott.Spatial.Bands.Input
