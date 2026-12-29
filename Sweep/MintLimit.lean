module

public import Sweep.MintData

/-! # Every length moment of the individual winding has the same intensity parameter -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile.Setup
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Schedule Marked
open Wind Wind.Resolvent Sweep.FilmEnergy
variable {v G : ℝ} (B : Setup v G)
include B
set_option exponentiation.threshold 200000

open Scene
variable {a L K : ℕ} [NeZero K] [NeZero L]

variable {b j C : ℕ}

variable {t : ℝ}
open Sweep.Grains


theorem moment_error (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : Tendsto (residue v G t) atTop (𝓝 0))
    (i : Axis) (e : ℕ) :
    Tendsto (fun L : ℕ => Sweep.Grains.moment v G e i L/L -
      Trial.amplitude t e * (Sweep.I v G i L/L)) atTop (𝓝 0) := by
  obtain ⟨a,p,C,h⟩ := B.supply
  obtain ⟨j,hj⟩ := (season_eventually a p C B.m B.w).exists
  let ε := fun L => residue v G t L + beadSlack L
  have hε : Tendsto ε atTop (𝓝 0) := by
    have he := hr.add slack_zero
    rw [add_zero] at he
    exact he
  refine Metric.tendsto_nhds.mpr fun ξ hξ => ?_
  let δ := ξ / (4*(amount e + 1))
  have hc := amount_nn e
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : amount e * δ ≤ ξ/4 := by
    unfold δ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hξ]
  have hu := Trial.energy_integrable B.calendar (2*v/G) G⁻¹ B.w a p C j v G i hε hδ
  filter_upwards [hu,B.readings,eventually_ge_atTop C,B.aligned ht e,B.aligned ht 0,
    hε.eventually (ge_mem_nhds (show 0 < ξ/8 by positivity))] with L hL hl hC he hz hε'
  have h₀ := h.1
  let : NeZero L := ⟨by omega⟩
  obtain ⟨P,hP⟩ := h.2 L hC (L^3) le_rfl
  obtain ⟨n,⟨hp,hs⟩,hf,hw,hm,h₁⟩ := (hP.and ((B.common h P).and
    ((hl _ _ P i).and ((he _ _ P i).and (hz _ _ P i))))).exists
  have ha : P.audited p C j v G n i := ⟨hj,hp,hs,hf,hw⟩
  have hx := hL _ n P ha (premium t) (premium_unit ht) hm.1
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (P.normalized ht h₁ hm) ?_
  linarith only [hd,mul_le_mul_of_nonneg_left hx hc,Set.mem_Iic.mp hε',hξ]

theorem physical_moment (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : Tendsto (residue v G t) atTop (𝓝 0))
    (i : Axis) {κ : ℝ} (h : Tendsto (fun L : ℕ => Sweep.I v G i L/L) atTop (𝓝 κ)) (e : ℕ) :
    Tendsto (fun L : ℕ => Sweep.Grains.moment v G e i L/L) atTop
      (𝓝 (Trial.amplitude t e * κ)) := by
  simpa only [sub_add_cancel,zero_add] using
    (B.moment_error ht hr i e).add (h.const_mul (Trial.amplitude t e))

end Mott.Profile.Setup
