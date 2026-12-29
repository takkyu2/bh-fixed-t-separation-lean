module

public import Sweep.PDMatch
public import Sweep.PDApproximate
public import Sweep.PDNorm

/-! # Compactness transfers the ranked mixed moments to continuous test functions -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open PD3 MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ} {k r : ℕ}

open Simplex
/-
The compact approximation argument adapts PD3/Passage.lean (Apache-2.0).
The finite averages and their convergence are for the canonical gas.
-/
def empirical (σ : Perm L) : Space :=
  ⟨ranked σ,descending_nonneg _,descending_anti _,ranked_prefix σ⟩

def limiting {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (u : Sticks) : Space := by
  refine ⟨fun i => a * pd u i,fun i => mul_nonneg ha.1 (pd_nonneg ..),
    fun i j h => mul_le_mul_of_nonneg_left (pd_anti u h) ha.1,?_⟩
  intro j
  rw [← mul_sum]
  exact (mul_le_of_le_one_right ha.1
    (((pd_summable u).sum_le_tsum _ (fun i _ => pd_nonneg u i)).trans (pd_le u))).trans ha.2

theorem limiting_meas {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) : Measurable (limiting ha) := by
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun i => ((measurable_pi_apply i).comp pd_measurable).const_mul a

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {F : Y → Space} 

theorem eval_int (h : Measurable F) (g : C(Space,ℝ)) :
    Integrable (fun y => g (F y)) μ :=
  (integrable_const ‖g‖).mono' (g.continuous.measurable.comp h).aestronglyMeasurable
    (Eventually.of_forall fun y => g.norm_coe_le_norm (F y))

theorem eval_diff (μ : Measure Y) [IsProbabilityMeasure μ] (h : Measurable F)
    (g f : C(Space,ℝ)) :
    |(∫ y, g (F y) ∂μ) - ∫ y, f (F y) ∂μ| ≤ ‖g-f‖ := by
  rw [← integral_sub (eval_int h g) (eval_int h f)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((eval_int h g).sub (eval_int h f)).abs
      (integrable_const ‖g-f‖) (fun y => ?_)).trans_eq ?_)
  · rw [← Real.norm_eq_abs]
    exact (g-f).norm_coe_le_norm _
  simp


def RankPass {v g : ℝ} (hθ : θminus v g ∈ Set.Icc (0:ℝ) 1) (f : C(Space,ℝ)) :=
  Tendsto (fun L => avg v g (fun σ : Perm L => f (empirical σ))) atTop
    (𝓝 (∫ u, f (limiting hθ u) ∂sticks))

variable {hθ : θminus v g ∈ Set.Icc (0:ℝ) 1} {y z : C(Space,ℝ)}

theorem RankPass.smul (h : RankPass hθ y) (r : ℝ) : RankPass hθ (r • y) := by
  simp only [RankPass,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,avg_scale]
  exact Tendsto.const_mul r h

theorem RankPass.add (p : RankPass hθ y) (q : RankPass hθ z) : RankPass hθ (y+z) := by
  unfold RankPass
  simp only [ContinuousMap.add_apply,avg_add,
    integral_add (eval_int (limiting_meas hθ) y) (eval_int (limiting_meas hθ) z)]
  exact Tendsto.add p q

theorem rank_pass (hv : 0 ≤ v) (hg : 0 ≤ g) (hs : SuccessorLaw v g)
    (hθ : θminus v g ∈ Set.Icc (0:ℝ) 1) (φ : C(Space,ℝ)) : RankPass hθ φ := by
  have hm (I : Type) [Fintype I] [DecidableEq I] (d : I → ℕ) : RankPass hθ (mon d) := by
    simp only [RankPass,mon_apply,empirical,limiting]
    exact mixed_limit hv hg hs (d := fun i => d i+2) (fun i => by omega)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨ψ,t,hψ⟩ := approximate (RankPass hθ) (fun _ => RankPass.smul)
    (fun _ _ => RankPass.add) hm φ (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp t (ε/3) (by positivity)] with L hL
  have a := avg_close hv hg (L := L) (F := fun σ => ψ (empirical σ))
    (H := fun σ => φ (empirical σ)) (U := fun _ => ‖ψ-φ‖)
    (fun σ => by rw [← Real.norm_eq_abs]; exact (ψ-φ).norm_coe_le_norm _)
  rw [avg_const hv hg] at a
  have b := eval_diff sticks (limiting_meas hθ) ψ φ
  rw [Real.dist_eq] at hL ⊢
  rw [abs_lt] at hL ⊢
  rw [abs_le] at a b
  constructor <;> linarith only [hL,a,b,hψ]

end Sweep
