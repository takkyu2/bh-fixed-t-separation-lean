module

public import Sweep.PhaseFull

/-! # Cooling after the thermodynamic limit with diverging coupling and exchange time -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem full_cooling :
    ∀ g : ℝ → ℝ, Tendsto g atTop atTop → Tendsto (fun v => 2*v/g v) atTop atTop →
      Tendsto (fun v => θminus v (g v)) atTop (𝓝 1) ∧
      Tendsto (fun v => θplus v (g v)) atTop (𝓝 1) ∧
      Tendsto (fun v => Pminus v (g v)) atTop (𝓝 (1/2)) ∧
      (∀ᶠ v : ℝ in atTop, ∀ i, Tendsto (Y v (g v) i) atTop (𝓝 0)) ∧
      ∀ i : Axis, Tendsto (fun v => liminf (fun L : ℕ => I v (g v) i L / L) atTop)
        atTop atTop := by
  intro d hd ht
  obtain ⟨c,hc,h⟩ := full_result
  have H (η : ℝ) (hη : 0 < η) : ∀ᶠ v : ℝ in atTop,
      0 ≤ v ∧ d v ∈ exchangePhase v c ∧ 1-η ≤ θminus v (d v) := by
    obtain ⟨s,F,_,_,_,_,_,he,_⟩ := h η hη
    filter_upwards [hd.eventually (eventually_ge_atTop F),ht.eventually (eventually_ge_atTop s),
      eventually_gt_atTop 0] with v hg hs hv
    exact ⟨hv.le,(he v hv (d v) hg hs).1,(he v hv (d v) hg hs).2.1⟩
  have hn := H 1 one_pos
  have hm : Tendsto (fun v => θminus v (d v)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [H (ε/2) (half_pos hε)] with v hv
    rw [Real.dist_eq,abs_lt]
    have hh := (Phase.unique_values hv.1 hv.2.1).2.2.1
    constructor <;> linarith only [hh,hε,hv.2.2]
  refine ⟨hm,hm.congr' (hn.mono fun v hv => (Phase.unique_values hv.1 hv.2.1).2.1),?_,?_,?_⟩
  · have hp := (hm.pow 2).div_const 2
    rw [one_pow] at hp
    exact hp.congr' (hn.mono fun _ hv => (Phase.unique_values hv.1 hv.2.1).2.2.2.symm)
  · filter_upwards [hn] with v hv
    obtain ⟨_,_,_,_,_,_,_,_,_,hx⟩ := hv.2.1
    exact fun i => (hx i).1
  intro i
  refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop hc)
  filter_upwards [hn] with v hv
  obtain ⟨_,_,κ,_,_,_,hle,_,_,hx⟩ := hv.2.1
  rw [(hx i).2.1.liminf_eq]
  exact hle

end Sweep
