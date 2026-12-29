module

public import Sweep.PhaseDensity

/-! # Reading the unique limits on the measurable exchange phase -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open MeasureTheory
namespace Phase

variable {c η : ℝ}

theorem unique_values (hv : 0 ≤ v) (h : g ∈ exchangePhase v c) :
    θminus v g = massLimit v g ∧ θminus v g = θplus v g ∧ θminus v g < 1 ∧
      Pminus v g = θminus v g ^ 2 / 2 := by
  obtain ⟨hg,_,hs,_,_,ha,hb,hp,_⟩ := (test v g c).mp h
  have hl : θminus v g = massLimit v g := tendsto_nhds_unique (θminus_limit hv hg.le)
    (hb.congr fun k => (ha k).liminf_eq.symm)
  have hu : θplus v g = massLimit v g := tendsto_nhds_unique (θplus_limit hv hg.le) hb
  exact ⟨hl,hl.trans hu.symm,hl.trans_lt hs,by rw [hl,Pminus,hp.liminf_eq]⟩

theorem measurable_high (hv : 0 ≤ v) (c η : ℝ) :
    MeasurableSet {g ∈ exchangePhase v c | 1-η ≤ θminus v g ∧ 1/2-η ≤ Pminus v g} := by
  have hh : {g ∈ exchangePhase v c | 1-η ≤ θminus v g ∧ 1/2-η ≤ Pminus v g} =
      {g ∈ exchangePhase v c | 1-η ≤ massLimit v g ∧ 1/2-η ≤ Pminus v g} := by
    ext g
    by_cases h : g ∈ exchangePhase v c
    · simp only [Set.mem_ofPred_eq,(unique_values hv h).1]
    · simp [h]
  rw [hh]
  exact both (measurable_phase v c)
    (both (measurableSet_le measurable_const (measurable_massLimit v))
      (measurableSet_le measurable_const (measurable_Pminus v)))

theorem close_to_full (hv : 0 ≤ v) (h : g ∈ exchangePhase v c) (he : 1-η ≤ θminus v g) :
    1/2-η ≤ Pminus v g := by
  rw [(unique_values hv h).2.2.2]
  linarith only [he,sq_nonneg (θminus v g - 1)]

end Phase

end Sweep
