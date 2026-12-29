module

public import Sweep.HeatShape

/-! # Periodic grid averages of derivatives along all integer sides -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def mesh (L : ℕ) := 2 * Real.pi / L
def node (L j : ℕ) := (j:ℝ) * mesh L
def slope (F : ℝ → ℝ) (L j : ℕ) :=
  (F (node L (j+1)) - F (node L j)) / mesh L

theorem node_succ (L j : ℕ) : node L (j+1) = node L j + mesh L := by
  simp [node,add_mul]

theorem node_end (hl : 0 < L) : node L L = 2 * Real.pi := by
  unfold node mesh; field_simp

theorem step_positive (hl : 0 < L) : 0 < mesh L := by
  unfold mesh; positivity

theorem grid_sum (F : ℝ → ℝ) (hl : 0 < L) :
    (∑ j ∈ range L, slope F L j) / L = (F (2*Real.pi) - F 0)/(2*Real.pi) := by
  simp only [slope,← sum_div,sum_range_sub (fun n => F (node L n)),node_end hl]
  rw [show node L 0 = 0 by simp [node],mesh]
  field_simp


theorem grid_derivative {F f : ℝ → ℝ} (h : ∀ x, HasDerivAt F (f x) x)
    (hf : Continuous f) :
    Tendsto (fun L : ℕ => (∑ i : Fin L, f (angle i)) / L) atTop
      (𝓝 ((F (2*Real.pi) - F 0)/(2*Real.pi))) := by
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have ht : Tendsto mesh atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Set.Icc 0 (2*Real.pi)))) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hδ)] with L hl hd
  have hm := step_positive hl
  have he (j : ℕ) (hj : j ∈ range L) : |f (node L j) - slope F L j| ≤ ε/2 := by
    have ha : 0 ≤ node L j := mul_nonneg (Nat.cast_nonneg _) hm.le
    have hb : node L (j+1) ≤ 2*Real.pi := by
      rw [← node_end hl]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj)) hm.le
    have hab : node L j < node L (j+1) := by rw [node_succ]; linarith
    obtain ⟨x,⟨ha',hb'⟩,hx⟩ := exists_hasDerivAt_eq_slope F f hab
      hF.continuousOn (fun x _ => h x)
    have he := hu (node L j) ⟨ha,hab.le.trans hb⟩ x ⟨ha.trans ha'.le,hb'.le.trans hb⟩ (by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ha'.le)]
      rw [node_succ] at hb'
      change mesh L < δ at hd
      linarith only [hb',hd])
    rw [Real.dist_eq,hx,show node L (j+1) - node L j = mesh L by rw [node_succ]; ring] at he
    exact he.le
  have hp : 0 < (L:ℝ) := by positivity
  have hc (i : Fin L) : angle i = node L i.val := by unfold angle node mesh; ring
  rw [Real.dist_eq,← grid_sum F hl]
  simp only [hc, Fin.sum_univ_eq_sum_range (fun j => f (node L j))]
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum he).trans_lt ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  nlinarith only [hp,hε]


end Bose
end Sweep
