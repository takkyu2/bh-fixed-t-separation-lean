module

public import Sweep.GridResponse

/-! # A summable bound after extracting the zero mode from the current -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem sine_gap (k : Site L) (i : Axis) : Real.sin (angle (k i))^2 ≤ gap k := by
  refine le_trans (b := bandEnergy (angle (k i))) ?_
    (single_le_sum (f := fun j => bandEnergy (angle (k j)))
      (fun _ _ => band_nonneg _) (mem_univ _))
  unfold bandEnergy
  nlinarith only [Real.sin_sq_add_cos_sq (angle (k i)),sq_nonneg (1-Real.cos (angle (k i)))]

theorem current_le (hv : 0 ≤ v) (i : Axis) (j : ℕ) (k : Site L) :
    |currentMode v i j k| ≤ 8 * mode (v/2) k^(j+1) := by
  have h := Real.add_one_le_exp ((((j:ℝ)+1)*v*gap k)/2)
  have hh : |2*Real.cos (angle (k i)) - 4*((j:ℝ)+1)*v*Real.sin (angle (k i))^2| ≤
      8 * Real.exp ((((j:ℝ)+1)*v*gap k)/2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (by positivity :
      0 ≤ 4*((j:ℝ)+1)*v*Real.sin (angle (k i))^2)]
    linarith only [h,Real.abs_cos_le_one (angle (k i)),mul_le_mul_of_nonneg_left
      (sine_gap k i) (by positivity : 0 ≤ 4*((j:ℝ)+1)*v)]
  have hm : 0 ≤ mode v k^(j+1) := pow_nonneg (Real.exp_pos _).le _
  rw [currentMode,abs_mul,abs_of_nonneg hm]
  refine (mul_le_mul_of_nonneg_left hh hm).trans_eq ?_
  rw [mul_left_comm,mode,mode,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

theorem cycle_le [NeZero L] (hv : 0 ≤ v) (i : Axis) (j : ℕ) :
    |cycleResponse L v i j - 2| ≤ 8 * q (mode (L := L) (v/2)) j := by
  have he : currentMode v i j (0:Site L) = 2 := by
    simp [currentMode,mode_none,angle]
  rw [cycleResponse,q,powers,
    ← add_sum_erase _ _ (mem_univ (0:Site L)),
    ← add_sum_erase _ (fun k : Site L => mode (v/2) k^(j+1)) (mem_univ (0:Site L)),
    he,mode_none,one_pow,add_sub_cancel_left,add_sub_cancel_left,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => current_le hv i j k)

def discrepancy (v : ℝ) (i : Axis) (L j : ℕ) :=
  (cycleResponse L v i j - 2)/((L^3:ℕ):ℝ) * ratio (mode (L := L) v) (L^3) j

theorem discrepancy_abs (hl : 0 < L) (v : ℝ) (i : Axis) (j : ℕ) :
    |discrepancy v i L j| ≤ |(cycleResponse L v i j - 2)/((L^3:ℕ):ℝ)| := by
  have : NeZero L := ⟨hl.ne'⟩
  have h := ratio_bounds (mode_q L v) (L^3) j
  rw [discrepancy,abs_mul,abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (abs_nonneg _) h.2

theorem discrepancy_le (hl : 0 < L) (hv : 2^45 ≤ v) (i : Axis) (j : ℕ) :
    |discrepancy v i L j| ≤ 8*(1000/(v/2)) * sieve j := by
  have : NeZero L := ⟨hl.ne'⟩
  refine (discrepancy_abs hl v i j).trans ?_
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ ((L^3:ℕ):ℝ))]
  refine (div_le_div_of_nonneg_right (cycle_le (by positivity : 0 ≤ v) i j)
    (by positivity)).trans ?_
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_q hl (by linarith only [hv] : 1 ≤ v/2) j)
    (by norm_num)


end Bose
end Sweep
