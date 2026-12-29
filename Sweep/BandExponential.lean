module

public import Sweep.BandRoom

/-! # The entropy factor in the local mixing bound is paid by the gap -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial.Bands
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Scale Patch Sweep.Chain
set_option exponentiation.threshold 200000
variable {L t a b p j m n Q N D : ℕ} {A : Bands} {R β : ℝ}


variable {d J s : ℕ}

theorem pair_decay (h : 2*((m+1)*(width d)^3)+d+s ≤ J) :
    pairSlack m d J ≤ Real.exp (-(s:ℝ)) := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) he (2*((m+1)*(width d)^3))) (Real.exp_pos (-(J:ℝ))).le)
    (Real.exp_pos (d:ℝ)).le) ?_
  rw [← Real.exp_nat_mul,mul_one,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hh : ((2*((m+1)*(width d)^3):ℕ):ℝ)+d+s ≤ J := by exact_mod_cast h
  linarith only [hh]

theorem pair_power (ht : 5 ≤ t) (hm : m+1 ≤ t) (hd : d ≤ t^6006) :
    pairSlack m d (gapSize t) * (t:ℝ)^20000 ≤ 1 := by
  have hi (i j : ℕ) (hij : i ≤ j) := Nat.pow_le_pow_right (by omega : 0 < t) hij
  have ha : 2*((m+1)*(width d)^3) ≤ t^18023 := by
    rw [show 18023 = 1+(1+6007*3) from rfl,pow_add,pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul hm (Nat.pow_le_pow_left (close_width ht hd) _))
  have he : 2*((m+1)*(width d)^3)+d+t^20000 ≤ gapSize t := by
    have hh := close_sum (by omega : 2 ≤ t) ha (hd.trans (hi _ _ (by decide)))
    exact (close_sum (by omega : 2 ≤ t) (hh.trans (hi _ 20000 (by decide))) le_rfl).trans
      (hi _ _ (by decide))
  have hs := pair_decay he
  rw [Nat.cast_pow,Real.exp_neg] at hs
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem volume_power (ht : 5 ≤ t) :
    (width (2*gapSize t+1):ℝ)^3 / ((blockSize t ^ 3:ℕ):ℝ) * (t:ℝ)^20000 ≤ 1 := by
  have hp : 0 < t := by omega
  have hu : 2 * gapSize t + 1 ≤ t^30001 := by
    exact le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) (close_width ht (le_refl (t^30000)))
  have ha := close_width ht hu
  rw [div_mul_eq_mul_div,div_le_one (by unfold blockSize; positivity)]
  have hh : width (2*gapSize t+1)^3 * t^20000 ≤ blockSize t ^ 3 := by
    refine (Nat.mul_le_mul_right (t^20000) (Nat.pow_le_pow_left ha 3)).trans ?_
    unfold blockSize
    rw [← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right hp (by decide)
  exact_mod_cast hh

end Mott.Spatial.Bands
