module

public import Sweep.TicketLimit

/-! # Removing the normalization and rank errors in the prescribed order -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem remove_delta {b c p : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ Z : ℝ, 1 ≤ Z → ∀ C : ℕ, 0 < C →
      2*b*p ≤ costMean C c b δ Z 0 b b 0) (C : ℕ) (hc : 0 < C) :
    2*b*p ≤ b^2*b + 2*(1/(C:ℝ)) + 4*b*((1/(C:ℝ))*(33*c)) := by
  have hC : (1:ℝ) ≤ C := by exact_mod_cast hc
  have ht : Tendsto (fun d => costMean C c b d C 0 b b 0) (𝓝[>] (0:ℝ))
      (𝓝 (costMean C c b 0 C 0 b b 0)) := by
    have hh : Continuous (fun d => costMean C c b d C 0 b b 0) := by
      unfold costMean Mott.Marked.outlay
      fun_prop
    exact hh.continuousWithinAt.tendsto
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  have hx := ge_of_tendsto ht (he.mono fun d hd => h d hd C hC C hc)
  simpa [costMean,Mott.Marked.outlay,one_div] using hx

theorem remove_rank {b c p : ℝ} (hb : 0 < b)
    (h : ∀ δ : ℝ, 0 < δ → ∀ Z : ℝ, 1 ≤ Z → ∀ C : ℕ, 0 < C →
      2*b*p ≤ costMean C c b δ Z 0 b b 0) : p ≤ b^2/2 := by
  have hv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using! (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hu := ((hv.const_mul 2).const_add (b^2*b)).add
    ((hv.mul_const (33*c)).const_mul (4*b))
  have hp := ge_of_tendsto hu ((eventually_gt_atTop 0).mono fun n hn => remove_delta h n hn)
  exact le_of_mul_le_mul_left (by linarith only [hp]) (by positivity : 0 < 2*b)

theorem half_at_point (hv : 1 ≤ v) (hg : 10^19 ≤ g)
    (hb : 0 < θminus v g)
    (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g)))
    {c : ℝ} (h : ∀ δ : ℝ, 0 < δ → ∀ Z : ℝ, 1 ≤ Z → ∀ C : ℕ, 0 < C →
      ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, Mott.Marked.thermal_bound L C k g⁻¹
        (Mott.beta (2*v/g) g⁻¹) c (θminus v g) δ Z) :
    limsup (P₂ v g) atTop ≤ (θminus v g)^2/2 := by
  obtain ⟨⟨f,hf,hw⟩,_⟩ := ordinary_limits hv hg
  have ha : Tendsto (area_error v g (θminus v g)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using!
      mass_moment hv hg (k := fun L => L^2) (tendsto_pow_atTop (by decide)) ht 1 one_pos
  apply remove_rank (c := c) hb
  intro δ hδ Z hZ C hC
  apply ge_of_tendsto (cost_tendsto C c (θminus v g) δ Z tendsto_const_nhds hw
    tendsto_const_nhds tendsto_const_nhds)
  exact Eventually.of_forall fun k =>
    cost_after_volume (by linarith) (by linarith) hb ht ha (hf k) (h δ hδ Z hZ C hC k)

end Sweep
