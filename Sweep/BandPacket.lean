module

public import Sweep.BandDiscount

/-! # Factoring the volume and inverse return scale out of the remaining costs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial.Bands
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Scale Patch Sweep.Chain
set_option exponentiation.threshold 131072
variable {L t a b p j m n Q N D : ℕ} {A : Bands} {R β : ℝ}
variable {u : Cutoffs} {v X E : ℝ}


def stimulus (Q J : ℕ) := 3*(160 * (Q:ℝ)^3 * 32008) + 8 * cutFactor Q J

def boundBase (Q m : ℕ) (u : Cutoffs) (v : ℝ) :=
  8*(48018*(3*v)) + stimulus Q u.J * packetPrice 1 Q m u (48018*(3*v)) + 1

theorem packet_pos (h : 0 ≤ X) (L Q m : ℕ) (u : Cutoffs) : 0 ≤ packetPrice L Q m u X := by
  have hi := islandPrice_pos Q m
  have hs := spending_pos Q u.J m u.t L u.R
  unfold packetPrice baseBudget
  positivity

theorem stimulus_pos (Q J : ℕ) : 0 ≤ stimulus Q J := by
  have := cutFactor_nonneg Q J
  unfold stimulus
  positivity

theorem bound_pos (hv : 0 ≤ v) (Q m : ℕ) (u : Cutoffs) : 0 ≤ boundBase Q m u v := by
  have := packet_pos (show 0 ≤ 48018*(3*v) by positivity) 1 Q m u
  have := stimulus_pos Q u.J
  unfold boundBase
  positivity

theorem packet_side (hL : 1 ≤ (L:ℝ)) (Q m : ℕ) (u : Cutoffs) (x : ℝ) :
    packetPrice L Q m u (x * (L:ℝ)^3) ≤ packetPrice 1 Q m u x * (L:ℝ)^3 := by
  let y := packetPrice L Q m u (x * (L:ℝ)^3)
  have hi : y + 2*(4/3*((L:ℝ)^3-1)) = packetPrice 1 Q m u x * (L:ℝ)^3 := by
    unfold y packetPrice baseBudget spending
    rw [Nat.cast_one]
    ring
  rw [← hi]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ hL))))

namespace Input
variable (h : A.Input L D)
include h

theorem side : (A.t:ℝ) ≤ (L:ℝ)^3 := by
  have hl := (h.base (by decide : 1 ≤ 32)).trans h.fits.run_le
  exact (Nat.cast_le.mpr hl).trans (le_self_pow₀ h.mass.side (by decide))

theorem freq : (A.t:ℝ) ≤ A.R :=
  (le_self_pow₀ h.rone (by decide : 100000 ≠ 0)).trans h.bottom

theorem move (x : ℝ) (hx : 0 ≤ x) : x / A.R * A.t ≤ x :=
  (mul_le_mul_of_nonneg_left h.freq (div_nonneg hx h.fits.scale.le)).trans_eq
    (div_mul_cancel₀ _ h.fits.scale.ne')

theorem rate_bound (u : Cutoffs) : A.rate u * A.t ≤ stimulus A.Q u.J := by
  rw [rate,packetRate,bulkRate,add_mul,mul_assoc,mul_assoc (8:ℝ),div_mul_cancel₀ _ h.rpos.ne']
  exact add_le_add (mul_le_mul_of_nonneg_left (h.move _ (by positivity)) (by norm_num)) le_rfl

end Input

end Mott.Spatial.Bands
