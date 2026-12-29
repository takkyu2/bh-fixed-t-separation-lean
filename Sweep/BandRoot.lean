module

public import Sweep.BandExponential

/-! # A power bound uniform in the number of microscopic time slices -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial.Bands
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Scale Patch Sweep.Chain
set_option exponentiation.threshold 131072
variable {L t a b p j m n Q N D : ℕ} {A : Bands} {R β : ℝ}


variable {d : ℕ}

theorem cube_power (ht : 5 ≤ t) (hm : m+1 ≤ t) (hd : d ≤ t^6006)
    (hc : reserveCost m β ≤ t) :
    cubeCost m d (gapSize t) (blockSize t) β * (t:ℝ)^20000 ≤ (t:ℝ)^2 := by
  have he := pair_power ht hm hd
  have hv := volume_power ht
  have hx : (4:ℝ) ≤ t := by exact_mod_cast (le_trans (by decide : 4 ≤ 5) ht)
  rw [cubeCost,mul_assoc,add_mul,mul_assoc (3:ℝ),pow_two]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (reserveCost_pos m β).le)
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  exact (add_le_add hv (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))).trans
    (by linarith only [hx])

theorem root_power (ht : 5 ≤ t) (hm : m+1 ≤ t) (hd : d ≤ t^6006)
    (hc : reserveCost m β ≤ t) :
    Real.sqrt (cubeCost m d (gapSize t) (blockSize t) β) * (t:ℝ)^1000 ≤ 1 := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have he := cube_power ht hm hd hc
  have hh : cubeCost m d (gapSize t) (blockSize t) β * ((t:ℝ)^1000)^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    rw [mul_assoc,← pow_mul,← pow_add,one_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by exact_mod_cast (show 1 ≤ t by omega)) (by decide : 1000*2+2 ≤ 20000))
      (cubeCost_nonneg _ _ _ _ _)).trans he
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow,Real.sq_sqrt (cubeCost_nonneg _ _ _ _ _),one_pow]
  exact hh

end Mott.Spatial.Bands
