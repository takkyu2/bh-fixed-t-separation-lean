module

public import Sweep.MacroCut
public import Sweep.BalanceEstimates

/-! # Canonical expectations of the simultaneous size and winding tests -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d ρ q : ℝ}

section
variable (hv : 0 ≤ v) (hg : 0 ≤ g) (d ρ q : ℝ) (i : Axis) (L : ℕ)
include hv hg

theorem macro_sum : HasSum (block v g (L := L) (fun _ => macroPart ρ 0 i)) (macroI v g ρ i L) := by
  refine (block_summable hv hg _ fun n h => ?_).hasSum
  obtain ⟨hp,hb⟩ := macro_bounds ρ 0 i h
  rw [abs_of_nonneg hp]
  exact hb.trans ((le_abs_self _).trans (weight_energy i h))

theorem macroKept_sum :
    HasSum (block v g (L := L) (fun _ => largeKept d ρ q i)) (macroKept v g d ρ q i L) := by
  refine (block_summable hv hg _ fun n h => ?_).hasSum
  obtain ⟨hp,hb⟩ := largeKept_bounds d ρ q i h
  rw [abs_of_nonneg hp]
  exact hb.trans ((le_abs_self _).trans (weight_energy i h))

theorem macroProb_sum :
    HasSum (block v g (L := L) (fun _ => largeEvent d ρ q i)) (macroProb v g d ρ q i L) := by
  refine (block_summable hv hg _ fun n h => ?_).hasSum
  unfold largeEvent
  split
  · rw [abs_one]; exact one_le_pow₀ (by norm_num)
  rw [abs_zero]; positivity

end

theorem macro_split (hl : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (d ρ : ℝ) (i : Axis) :
    macroI v g ρ i L ≤ macroKept v g d ρ (q*ρ) i L + (I v g i L - retained v g d i L) + q := by
  refine hasSum_le (fun n => ?_) (macro_sum hv hg ρ i L)
    (((macroKept_sum hv hg d ρ (q*ρ) i L).add ((energy_sum hv hg i L).sub
      (kept_sum hv hg d i L))).add (show HasSum _ q from by
        simpa only [one_mul] using (mass_sum hv hg L).mul_right q))
  simp only [block,sum_mul,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  rw [← mul_sub,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (largeKept_split hl hq d ρ i h) (mass_nonneg hv hg h)

theorem macro_prob (hl : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (ρ q : ℝ) (i : Axis) :
    macroKept v g d ρ q i L ≤ cap d L * macroProb v g d ρ q i L := by
  refine hasSum_le (fun n => ?_) (macroKept_sum hv hg _ _ _ _ _) ((macroProb_sum hv hg _ _ _ _ _).mul_left _)
  rw [block,block,mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (largeKept_le hl hd _ _ i h) (mass_nonneg hv hg h)

end Kernel
end Sweep

