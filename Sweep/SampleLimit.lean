module

public import Sweep.SampleCount
public import Sweep.SampleSymmetry

/-! # Normalization of the successor law including the empty sample -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Mott.Profile Mott.Marks
variable {r b C d k : ℕ} {i j : Fin r} {τ : Equiv.Perm (Fin r)} {δ : ℝ}


theorem order_total (hv : 0 ≤ v) (hg : 0 ≤ g) (r : ℕ) (hL : 0 < L) :
    |(∑ τ : Equiv.Perm (Fin r), succession v g τ L) - moment v g r L| ≤
      (r:ℝ)^2 * (1/((L^3:ℕ):ℝ)) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  have he (σ : Perm L) := score_all (L^2) r σ
  simp only [ticket_mass] at he
  have hm := avg_close hv hg he
  rw [avg_const hv hg] at hm
  have ht : avg v g (fun σ : Perm L => ∑ τ : Equiv.Perm (Fin r), score (L^2) τ σ) =
      ∑ τ : Equiv.Perm (Fin r), succession v g τ L := by
    simp only [succession,avg,mul_sum]
    rw [sum_comm]
  rwa [ht] at hm

theorem order_sum_limit (hv : 1 ≤ v) (hg : 10^19 ≤ g)
    (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g))) (r : ℕ) :
    Tendsto (fun L => ∑ τ : Equiv.Perm (Fin r), succession v g τ L) atTop
      (𝓝 ((θminus v g)^r)) := by
  have he : Tendsto (fun L => (∑ τ : Equiv.Perm (Fin r), succession v g τ L) -
      moment v g r L) atTop (𝓝 0) := by
    have hh := (small_volume_term 1).const_mul ((r:ℝ)^2)
    rw [mul_zero] at hh
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [eventually_gt_atTop 0,hh.eventually (gt_mem_nhds hε)] with L hL h
    rw [Real.dist_eq,sub_zero]
    exact (order_total (by linarith) (by linarith) r hL).trans_lt h
  simpa only [sub_add_cancel,zero_add] using! he.add (moment_limit hv hg ht r)

theorem order_limit (hv : 1 ≤ v) (hg : 10^19 ≤ g)
    (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g)))
    (hs : orderSymmetric v g) (τ : Equiv.Perm (Fin r)) :
    Tendsto (succession v g τ) atTop (𝓝 ((θminus v g)^r / r.factorial)) := by
  have h := tendsto_finsetSum univ fun (e : Equiv.Perm (Fin r)) _ => hs r e
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_zero] at h
  have h₀ := ((order_sum_limit hv hg ht r).sub h).div_const (r.factorial:ℝ)
  have hp : (r.factorial:ℝ) ≠ 0 := by positivity
  simpa only [sub_sub_cancel,mul_div_cancel_left₀ _ hp,sub_zero,sub_add_cancel,zero_add]
    using! (hs r τ).add h₀

end Sweep
