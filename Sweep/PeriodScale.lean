module

public import Sweep.TileChance

/-! # A standard length threshold independent of all polylogarithmic budgets -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial.Bands.Input
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Scale Patch Sweep.Chain
set_option exponentiation.threshold 2500000
variable {L t a b p j m n Q N D : ℕ} {A : Bands} {R β : ℝ}
variable (h : A.Input L D)
include h


variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
  {s : X → Site L} {g : Axis → X → ℝ} {E : Switches ι X} {η : ℝ} {F : ℕ}


theorem threshold_fee : Bound (A.t:ℝ) ((A.t:ℝ)^8000*A.r*A.H) 0 := by
  have hl : (A.t:ℝ)^8000 ≤ L := by exact_mod_cast h.room_for (by decide)
  have hd : (D:ℝ) ≤ L := (le_self_pow₀ h.mass.one (by decide : 2400 ≠ 0)).trans h.mass.space
  have hh := ((Nat.cast_le (α := ℝ)).mpr h.count).trans hd
  have hr := h.fits.small
  refine Bound.zero (by positivity) ?_ _
  rw [h.density,Window.coarse,← mul_div_assoc,div_mul_eq_mul_div,div_le_one h.mass.volume]
  rw [pow_succ (L:ℝ) 2,pow_two]
  exact mul_le_mul (mul_le_mul hl hd (by positivity) (by positivity)) hh (by positivity) (by positivity)

theorem reserve_fee (hd : η ≤ A.r)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * tileRisk E η s A.Q A.m F) 0) :
    Bound (A.t:ℝ) (openingRisk E A.r s A.Q A.m F * A.H) 0 := by
  have hl : (L:ℝ) ≤ ((L:ℝ)^12)^18 := by
    rw [← pow_mul]
    exact le_self_pow₀ h.mass.side (by decide)
  have hp : (0:ℝ) < L := zero_lt_one.trans_le h.mass.side
  have he : openingRisk E η s A.Q A.m F ≤ 1/(L:ℝ) := by
    rw [le_div_iff₀ hp,mul_comm]
    refine (mul_le_mul_of_nonneg_right hl (openingRisk_nn _ _ _ _ _ _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (opening_tile _ _ _ _ _ _) (by positivity)).trans
      (ho.2.trans_eq (pow_zero _))
  exact ⟨mul_nonneg (openingRisk_nn _ _ _ _ _ _) (Nat.cast_nonneg _),
    (mul_le_mul_of_nonneg_right ((risk_decreases _ hd _ _ _ _).trans he)
      (Nat.cast_nonneg _)).trans h.side_fee.2⟩

theorem cut_fee (hd : η ≤ A.r)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * tileRisk E η s A.Q A.m F) 0) :
    (A.t:ℝ)^8000*A.r + cutRisk E A.r s A.Q A.m F A.N A.H ≤ 1 / (A.t:ℝ)^980 := by
  have hk := h.threshold_fee.add (h.long_fee.add
    (h.fee_bound.add (h.reserve_fee hd ho) h.rtwo) h.rtwo) h.rtwo
  have h₁ := (hk.weaken (j := 20) h.rone (by decide)).2
  rw [le_div_iff₀ (pow_pos h.rpos _)]
  apply le_of_mul_le_mul_right _ (pow_pos h.rpos 20)
  rw [one_mul,mul_assoc,← pow_add,show 980+20 = 1000 by decide,← h.cutoff_eq]
  simpa only [cutRisk,long,add_mul] using h₁

end Mott.Spatial.Bands.Input
