module

public import Sweep.DuoResult

/-! # Cauchy convergence of individual winding per side over all integer tori -/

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


theorem cauchy_intensity (i : Axis) :
    CauchySeq (fun L : ℕ => Sweep.I v G i L/L) := by
  obtain ⟨a,p,C,h⟩ := B.supply
  obtain ⟨j,hj⟩ := (season_eventually a p C B.m B.w).exists
  refine Metric.cauchySeq_iff.mpr ?_
  intro ξ hξ
  obtain ⟨N,hN⟩ := Trial.Duo.threshold B.calendar (2*v/G) G⁻¹ B.w a p C j v G i hξ
  obtain ⟨D,hD⟩ := eventually_atTop.mp B.readings
  refine ⟨max N (max C D),?_⟩
  intro L hL M hM
  obtain ⟨hl,hl',hl''⟩ := show N ≤ L ∧ C ≤ L ∧ D ≤ L by simpa [max_le_iff] using hL
  obtain ⟨hm,hm',hm''⟩ := show N ≤ M ∧ C ≤ M ∧ D ≤ M by simpa [max_le_iff] using hM
  have hc := h.1
  let : NeZero L := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  let K := max (L^3) (M^3)
  let : NeZero K := ⟨(lt_of_lt_of_le (pow_pos (NeZero.pos L) 3) (le_max_left _ _)).ne'⟩
  obtain ⟨P,hP⟩ := h.2 L hl' K (le_max_left _ _)
  obtain ⟨Q,hQ⟩ := h.2 M hm' K (le_max_right _ _)
  have ha : ∀ᶠ n in atTop, P.audited p C j v G n i := by
    filter_upwards [hP,B.common h P,hD L hl'' K a P i] with n hp hf hr
    exact ⟨hj,hp.1,hp.2,hf,hr⟩
  have hb : ∀ᶠ n in atTop, Q.audited p C j v G n i := by
    filter_upwards [hQ,B.common h Q,hD M hm'' K a Q i] with n hq hf hr
    exact ⟨hj,hq.1,hq.2,hf,hr⟩
  obtain ⟨n,ha,hb⟩ := (ha.and hb).exists
  rw [Real.dist_eq]
  exact hN L M K n hl hm P Q ha hb

theorem intensity (i : Axis) :
    ∃ d : ℝ, Tendsto (fun L : ℕ => Sweep.I v G i L/L) atTop (𝓝 d) :=
  cauchySeq_tendsto_of_complete (B.cauchy_intensity i)

end Mott.Profile.Setup
