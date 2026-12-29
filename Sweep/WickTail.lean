module

public import Sweep.WickJoint

/-! # Summable bounds for the increments of the spatial current -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {L M m a C j k p b t D : ℕ} {w : ℝ}

set_option exponentiation.threshold 250000000000


variable {e l : ℕ}


theorem groups_sum {q : ℕ} (hq : 0 < q) :
    Summable (fun i : ℕ => (1:ℝ) / 2^(i/q)) := by
  let z := (1/2:ℝ)^((q:ℝ)⁻¹)
  have hz : 0 ≤ z := by unfold z; positivity
  have ht : z < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have he : z^q = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) hq.ne'
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_geometric_of_lt_one hz ht).mul_left 2)
  intro i
  have hi : i ≤ q*(i/q+1) := by
    have := Nat.mod_add_div i q
    have := Nat.mod_lt i hq
    rw [mul_add,mul_one]
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz ht.le hi) (by norm_num))
  rw [pow_mul,he,pow_succ,div_pow,one_pow]
  exact le_of_eq (by ring)

theorem scales_sum (j : ℕ) : Summable (slopeScale j) := by
  have hh := (groups_sum (by decide : 0 < groupSize)).mul_left (Real.sqrt (jointCost j))
  unfold slopeScale
  simpa only [slopeScale,levelGain,Nat.cast_pow,Nat.cast_ofNat,mul_one_div] using hh

def remaining (j l : ℕ) := ∑' k, slopeScale j (k+l)

theorem remaining_zero (j : ℕ) : Tendsto (remaining j) atTop (𝓝 0) :=
  tendsto_sum_nat_add (slopeScale j)

theorem remaining_nn (j l : ℕ) : 0 ≤ remaining j l :=
  tsum_nonneg fun _ => slopeScale_nn _ _

theorem remaining_step (j l : ℕ) :
    remaining j l = slopeScale j l + remaining j (l+1) := by
  have hh : Summable (fun k => slopeScale j (k+l)) :=
    (summable_nat_add_iff l).mpr (scales_sum j)
  rw [remaining,hh.tsum_eq_zero_add]
  simp only [zero_add,remaining,show ∀ k, k+1+l = k+(l+1) by intro k; omega]

end Mott.Scene.Trial
