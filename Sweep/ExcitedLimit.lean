module

public import Sweep.AngleGrid
public import Sweep.Sieve

/-! # Thermodynamic limit of the trace of a single cycle -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

/-- The excitation density of one length j+1 at the free endpoint. -/
def idealTerm (v : ℝ) (j : ℕ) :=
  ((∫ x in (0:ℝ)..(((2:ℕ):ℝ)*Real.pi), Real.exp (-(v*((j:ℝ)+1)) * (((2:ℕ):ℝ)*(1-Real.cos x)))) /
    (((2:ℕ):ℝ)*Real.pi))^3

def idealMass (v : ℝ) := 1 - ∑' j : ℕ, idealTerm v j

namespace Bose

def heatInt (t : ℝ) := (∫ x in (0:ℝ)..(2*Real.pi), heatLine t x)/(2*Real.pi)

theorem heat_cont (t : ℝ) : Continuous (heatLine t) := by
  unfold heatLine bandEnergy; fun_prop

theorem grid_limit (t : ℝ) :
    Tendsto (fun L : ℕ => peak L t / L) atTop (𝓝 (heatInt t)) := by
  have h := heat_cont t
  have he (x : ℝ) :
      HasDerivAt (fun u => ∫ z in (0:ℝ)..u, heatLine t z) (heatLine t x) x :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  simpa only [peak,heatInt,intervalIntegral.integral_same,sub_zero] using grid_derivative he h

theorem volume_top :
    Tendsto (fun L : ℕ => ((L^3:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))

theorem inverse_volume :
    Tendsto (fun L : ℕ => 1/((L^3:ℕ):ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop volume_top

theorem q_limit (v : ℝ) (j : ℕ) :
    Tendsto (fun L : ℕ => q (mode (L := L) v) j / ((L^3:ℕ):ℝ)) atTop
      (𝓝 (idealTerm v j)) := by
  have h := ((grid_limit (v*((j:ℝ)+1))).pow 3).sub inverse_volume
  simp only [sub_zero,div_pow] at h
  simp only [q,cube_trace,sub_div,Nat.cast_pow]
  simpa only [idealTerm,heatInt,heatLine,bandEnergy,Nat.cast_ofNat,Nat.cast_pow] using h

theorem idealTerm_bound (hv : 1 ≤ v) (j : ℕ) :
    0 ≤ idealTerm v j ∧ idealTerm v j ≤ (1000/v) * sieve j := by
  constructor
  · apply ge_of_tendsto (q_limit v j)
    filter_upwards [eventually_gt_atTop 0] with L hl
    have : NeZero L := ⟨hl.ne'⟩
    exact div_nonneg (mode_q _ _ _) (by positivity)
  apply le_of_tendsto (q_limit v j)
  filter_upwards [eventually_gt_atTop 0] with L hl
  exact norm_q hl hv j

theorem ideal_summable (hv : 1 ≤ v) : Summable (idealTerm v) :=
  Summable.of_nonneg_of_le (fun j => (idealTerm_bound hv j).1)
    (fun j => (idealTerm_bound hv j).2) (sieve_sum.mul_left _)


end Bose
end Sweep
