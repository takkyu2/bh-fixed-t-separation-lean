module

public import Sweep.Model

/-! # Borel measurability along the fixed-temperature sweep -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open MeasureTheory
open scoped Matrix.Norms.Operator

theorem continuous_seam (v : ℝ) (σ : Perm L) : Continuous fun g => seam v g σ := by
  have h : Continuous fun g : ℝ => -v • H L g := by
    unfold H
    fun_prop
  exact continuous_finsetSum _ fun x _ => (exp_continuous.comp h).matrix_elem x (x ∘ σ)

theorem continuous_Z (L : ℕ) (v : ℝ) : Continuous fun g => Z L v g :=
  (continuous_finsetSum _ fun σ _ => continuous_seam v σ).div_const _

theorem measurable_law (v : ℝ) (σ : Perm L) : Measurable fun g => law v g σ :=
  (continuous_seam v σ).measurable.div (measurable_const.mul (continuous_Z L v).measurable)

theorem measurable_pair (L : ℕ) (v : ℝ) : Measurable fun g => P₂ v g L :=
  Finset.measurable_fun_sum _ fun σ _ => (measurable_law v σ).mul measurable_const

theorem continuous_rate (v : ℝ) (x : Config L) (e : Event L) :
    Continuous fun g => rate v g x e := by
  cases e with
  | none =>
    simp only [rate,Option.elim_none,shift]
    fun_prop
  | some p => exact continuous_const

theorem continuous_weight (v : ℝ) (x : Config L) (w : Word L n) :
    Continuous fun g => weight v g x w := by
  unfold weight
  generalize List.ofFn w = l
  induction l generalizing x with
  | nil => exact continuous_const
  | cons e l ih => exact (continuous_rate v x e).mul (ih _)

theorem measurable_mass (v : ℝ) (h : History L n) : Measurable fun g => mass v g h := by
  unfold mass
  apply Measurable.div
  · apply Measurable.mul
    · unfold shift; fun_prop
    · split
      · exact measurable_const.mul (continuous_weight v h.2.1 h.2.2).measurable
      · exact measurable_const
  · exact measurable_const.mul (continuous_Z L v).measurable

theorem measurable_Y (L : ℕ) (v : ℝ) (i : Axis) : Measurable fun g => Y v g i L := by
  unfold Y total
  exact (Measurable.tsum fun n => Finset.measurable_fun_sum _ fun h _ =>
    (measurable_mass v h).mul measurable_const).div measurable_const

theorem measurable_Yplus (v : ℝ) (i : Axis) : Measurable fun g => Yplus v g i :=
  Measurable.limsup (fun L => measurable_Y L v i)

theorem measurable_Pminus (v : ℝ) : Measurable (Pminus v) :=
  Measurable.liminf (fun L => measurable_pair L v)

theorem measurable_normal (v : ℝ) (i : Axis) : MeasurableSet (normal v i) :=
  (measurableSet_lt measurable_const measurable_id).inter
    ((measurableSet_eq_fun (measurable_Yplus v i) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_Pminus v)))

end Sweep
