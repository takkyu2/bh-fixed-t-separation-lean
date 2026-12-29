module

public import Sweep.ScaleWedge

/-! # The exact growth exponent from matching powers of the volume scale -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


variable {x : ℕ → ℝ} {c δ : ℝ} {a : ℕ}

theorem log_power_zero (a : ℕ) (hδ : 0 < δ) :
    Tendsto (fun L : ℕ => ((Nat.log 2 L:ℝ)^a)/(L:ℝ)^δ) atTop (𝓝 0) := by
  have hh : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (2^m : ℕ)] with L hL using Nat.le_log_of_pow_le (by decide) hL
  have h := (tendsto_pow_const_div_const_pow_of_one_lt a
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hδ)).comp hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun L => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  change ((2:ℝ)^δ)^(Nat.log 2 L) ≤ _
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm,Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hL.ne') hδ.le

theorem less_than_power (hδ : 0 < δ)
    (h : ∀ᶠ L in atTop, 0 ≤ x L ∧ x L / L ≤ (Nat.log 2 L:ℝ)^a) :
    Tendsto (fun L : ℕ => x L / (L:ℝ)^(1+δ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (log_power_zero a hδ) ?_ ?_
  · filter_upwards [h] with L hl using div_nonneg hl.1 (by positivity)
  filter_upwards [h,eventually_gt_atTop 0] with L hl hL
  rw [Real.rpow_add (by positivity),Real.rpow_one,← div_div]
  exact div_le_div_of_nonneg_right hl.2 (by positivity)

theorem power_one (hc : 0 < c)
    (h : ∀ᶠ L in atTop, c ≤ x L / L ∧ x L / L ≤ (Nat.log 2 L:ℝ)^a) :
    Tendsto (fun L : ℕ => Real.log (x L) / Real.log L) atTop (𝓝 1) := by
  have ht : Tendsto (fun L : ℕ => Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun L : ℕ => 1 + Real.log c / Real.log L) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := Real.log c) |>.div_atTop ht).const_add 1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h,eventually_gt_atTop 1,h₁.eventually (lt_mem_nhds
    (show 1-ε < 1 by linarith)),(log_power_zero a hε).eventually (gt_mem_nhds zero_lt_one)]
    with L hl hL he hu
  have hp : 1 < (L:ℝ) := by exact_mod_cast hL
  have hh := Real.log_pos hp
  have hr := (le_div_iff₀ (by positivity : 0 < (L:ℝ))).mp hl.1
  have hx : 0 < x L := lt_of_lt_of_le (by positivity) hr
  rw [Real.dist_eq,abs_lt]
  constructor
  · have hl := Real.log_le_log (by positivity) hr
    rw [Real.log_mul hc.ne' (by positivity)] at hl
    have hl' := div_le_div_of_nonneg_right hl hh.le
    rw [add_div,div_self hh.ne'] at hl'
    linarith
  have ha := hl.2.trans_lt ((div_lt_one (by positivity : 0 < (L:ℝ)^ε)).mp hu)
  have ht := Real.log_lt_log hx ((div_lt_iff₀ (by positivity : 0 < (L:ℝ))).mp ha)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity)] at ht
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hh]
  linarith

end Sweep
