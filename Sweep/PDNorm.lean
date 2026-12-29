module

public import Sweep.PDSimplex
public import Mathlib

/-! # On decreasing subprobability sequences the product topology controls every finite ℓᵖ with p > 1 -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace PD3
set_option synthInstance.maxSize 512

/-- A total map. The theorem verifies membership separately for both sequences. -/
def pack (p : ℝ) (x : ℕ → ℝ) : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) :=
  if h : Memℓp x (ENNReal.ofReal p) then ⟨x,h⟩ else 0

namespace Simplex
variable {p : ℝ}

theorem member (hp : 1 < p) (x : Space) : Memℓp x.val (ENNReal.ofReal p) := by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
  refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i => ?_) (seq_sum x)
  rw [Real.norm_eq_abs,abs_of_nonneg (nn _ _)]
  exact Real.rpow_le_self_of_le_one (nn _ _) (unit _ _) hp.le

theorem unpack (hp : 1 < p) (x : Space) :
    (pack p x.val : ℕ → ℝ) = x.val := by
  rw [pack,dite_eq_left (member hp x)]

theorem gap_continuous (hp : 1 < p) (y : Space) :
    Continuous fun x : Space => ∑' i, ‖x.val i - y.val i‖^p := by
  have hn : 0 ≤ p := by linarith
  have he : Summable (fun i : ℕ => 1 / ((i:ℝ)+1)^p) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr hp)
  refine continuous_tsum (f := fun i (x : Space) => ‖x.val i - y.val i‖^p)
    (fun i => ?_) he (fun i x => ?_)
  · exact (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).norm.rpow_const
      (fun _ => .inr hn)
  have h : ‖x.val i - y.val i‖ ≤ 1/((i:ℝ)+1) := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [nn x i,nn y i,point x i,point y i]
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (Real.rpow_le_rpow (norm_nonneg _) h hn).trans_eq ?_
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow]

theorem continuous_pack (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    Continuous (fun x : Space => pack p x.val) := by
  have hn : 0 < p := by linarith
  have ht := ENNReal.toReal_ofReal hn.le
  have hu : 0 < (ENNReal.ofReal p).toReal := ht.symm ▸ hn
  rw [continuous_iff_continuousAt]
  intro y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun x : Space => ‖pack p x.val - pack p y.val‖) := by
    simp only [lp.norm_eq_tsum_rpow hu,lp.coeFn_sub,unpack hp,Pi.sub_apply,ht]
    exact (gap_continuous hp y).rpow_const fun _ => .inr (by positivity)
  simpa only [sub_self,norm_zero] using! (hc.tendsto y)

end Simplex
end PD3
