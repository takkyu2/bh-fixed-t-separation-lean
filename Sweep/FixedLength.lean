module

public import Sweep.IdealPairs
public import Sweep.Limits

/-! # Fixed lengths first, followed by the length threshold -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem normalized (hw : ∀ j, 0 ≤ q w j) (n : ℕ) :
    (∑ j ∈ range n, (q w j + 1) * ratio w n j) = n := by
  simp only [q,sub_add_cancel,ratio,← mul_div_assoc,← sum_div,← coefficient_rule]
  exact mul_div_cancel_right₀ _ (coeff_pos hw n).ne'

theorem cutoff (n k : ℕ) (hk : k ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ range n, if k ≤ j then f j else 0) + (∑ j ∈ range k, f j) =
      ∑ j ∈ range n, f j := by
  have he : (∑ j ∈ range n, if j < k then f j else 0) = ∑ j ∈ range k, f j := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [← he,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : k ≤ j
  · simp [h,h.not_gt]
  simp [h,lt_of_not_ge h]

theorem above_fixed (hw : ∀ j, 0 ≤ q w j) (hk : m ≤ n) :
    (n:ℝ) - meanCount w m - m ≤ massAbove w n m ∧
    massAbove w n m ≤ primary w n + meanCount w n - meanCount w m := by
  constructor
  · have he := cutoff n m hk (fun j => (q w j + 1) * ratio w n j)
    have hu : (∑ j ∈ range m, (q w j + 1) * ratio w n j) ≤ meanCount w m + m := by
      refine (sum_le_sum fun j _ => mul_le_of_le_one_right
        (add_nonneg (hw j) zero_le_one) (ratio_bounds hw n j).2).trans_eq ?_
      simp [sum_add_distrib,meanCount]
    have ht : massAbove w n m =
        ∑ j ∈ range n, if m ≤ j then (q w j + 1) * ratio w n j else 0 := by
      simp only [massAbove,select,Nat.lt_succ_iff,mul_ite,ite_mul,mul_zero,zero_mul,mul_one]
    rw [normalized hw n] at he
    rw [ht]
    linarith only [he,hu]
  refine (above_bounds hw n m).2.trans_eq ?_
  have he := cutoff n m hk (q w)
  unfold meanCount
  linarith only [he]

theorem ideal_partial (v : ℝ) (k : ℕ) :
    Tendsto (fun L => meanCount (mode (L := L) v) k / ((L^3:ℕ):ℝ))
      atTop (𝓝 (∑ j ∈ range k, idealTerm v j)) := by
  simp only [meanCount,sum_div]
  exact tendsto_finsetSum _ fun j _ => q_limit v j


theorem ideal_fixed (hv : 2^45 ≤ v) (k : ℕ) :
    Tendsto (tail v 0 k) atTop (𝓝 (1-∑ j ∈ range k, idealTerm v j)) := by
  have hl := ((tendsto_const_nhds (x := (1:ℝ))).sub (ideal_partial v k)).sub
    ((tendsto_const_nhds (x := (k:ℝ))).div_atTop volume_top)
  have hu := ((primary_limit hv).add (thermal_average (cool hv))).sub (ideal_partial v k)
  rw [sub_zero] at hl
  rw [idealMass,sub_add_cancel] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0,above_volume k] with L hl hk <;>
    have : NeZero L := ⟨hl.ne'⟩
  · have hp : 0 < ((L^3:ℕ):ℝ) := by positivity
    rw [free_tail hl,← div_self hp.ne',← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (above_fixed (mode_q L v) hk.le).1 hp.le
  rw [free_tail hl,← add_div,← sub_div]
  exact div_le_div_of_nonneg_right (above_fixed (mode_q L v) hk.le).2 (by positivity)

theorem ideal_infinite (hv : 2^45 ≤ v) :
    θminus v 0 = idealMass v ∧ θplus v 0 = idealMass v := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (ideal_summable (cool hv)).hasSum.tendsto_sum_nat
  have hp : 0 ≤ v := by positivity
  refine ⟨tendsto_nhds_unique (θminus_limit hp le_rfl) ?_,
    tendsto_nhds_unique (θplus_limit hp le_rfl) ?_⟩
  · exact h.congr (fun k => (ideal_fixed hv k).liminf_eq.symm)
  exact h.congr (fun k => (ideal_fixed hv k).limsup_eq.symm)


end Bose
end Sweep
