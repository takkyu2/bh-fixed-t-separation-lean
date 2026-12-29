module

public import Sweep.LegExpect

/-! # A vanishing cycle-velocity second moment from bounded observations -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Kernel

theorem linear_mark {d : ℕ} (hd : 0 < d) :
    Tendsto (fun L : ℕ => L/d) atTop atTop ∧
    (∀ L : ℕ, L/d ≤ L^2) ∧ (∀ L : ℕ, L/d * L ≤ L^3) := by
  refine ⟨tendsto_atTop.2 (fun k => ?_),fun L =>
    (Nat.div_le_self _ _).trans (Nat.le_self_pow (by decide) L),fun L => ?_⟩
  · filter_upwards [eventually_ge_atTop (k*d)] with L hL
    exact (Nat.le_div_iff_mul_le hd).mpr hL
  rw [pow_succ L 2]
  exact Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans (Nat.le_self_pow (by decide) L))

theorem velocity_limit (hv : 0 ≤ v) (hg : 0 < g) (i : Axis)
    (ht : Tendsto (fun L => 2 * total v g i L / (L:ℝ)^4) atTop (𝓝 0))
    (hz : ∀ d : ℕ, 0 < d → ∀ R : ℝ, 0 < R →
      Tendsto (fun L : ℕ => observedBias v g (L/d) (boundedLeg R i (L := L))) atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => I v g i L / (L:ℝ)^4) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (80 * Real.exp (price v g))
  rw [mul_zero] at he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R,hR,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (he.eventually (gt_mem_nhds hε))).exists
  obtain ⟨d,hd⟩ := exists_nat_gt (2*R)
  have hd' : 0 < d := Nat.cast_pos.mp (by linarith : (0:ℝ) < d)
  have hx := (ht.sub ((hz d hd' R hR).const_mul (R^2))).add_const
    (80 * Real.exp (price v g) * Real.exp (-R))
  rw [mul_zero,sub_zero,zero_add] at hx
  filter_upwards [eventually_ge_atTop d,hx.eventually (gt_mem_nhds hr)] with L hL hh
  have hm : 2 * R * ((L/d:ℕ):ℝ) ≤ L :=
    (mul_le_mul_of_nonneg_right hd.le (by positivity)).trans
      (by exact_mod_cast (Nat.mul_div_le L d))
  have hn : 0 ≤ I v g i L :=
    tsum_nonneg fun n => sum_nonneg fun h _ => mul_nonneg (mass_nonneg hv hg.le h)
      (sum_nonneg fun _ _ => sq_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hn (by positivity))]
  exact (scaled_bound hv hg hR (hd.trans_le (Nat.cast_le.mpr hL)) hm i).trans_lt hh

theorem scaled_total_limit {C : ℝ} (i : Axis)
    (ht : ∀ᶠ L : ℕ in atTop, 0 ≤ total v g i L ∧ total v g i L ≤ C * Real.exp (-(L:ℝ))) :
    Tendsto (fun L => 2 * total v g i L / (L:ℝ)^4) atTop (𝓝 0) := by
  have hf : Tendsto (fun L : ℕ => 2 * (C * Real.exp (-(L:ℝ)))) atTop (𝓝 0) := by
    simpa using! ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
      C).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf ?_ ?_
  · filter_upwards [ht] with L h
    exact div_nonneg (mul_nonneg zero_le_two h.1) (by positivity)
  filter_upwards [ht,eventually_ge_atTop 1] with L h hl
  exact (div_le_self (mul_nonneg zero_le_two h.1) (one_le_pow₀ (by exact_mod_cast hl))).trans
    (mul_le_mul_of_nonneg_left h.2 zero_le_two)

end Sweep
