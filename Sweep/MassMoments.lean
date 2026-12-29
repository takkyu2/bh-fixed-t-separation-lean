module

public import Sweep.Concentration

/-! # Convergence of all positive moments of the centered long-cycle mass -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem pow_modulus (p : ℝ) (hp : 0 < p) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∀ t : ℝ, |t| ≤ 1 → |t|^p ≤ η + B*t^2 := by
  have ht : Tendsto (fun x : ℝ => x^p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => x^p) := continuous_id.rpow_const
      (fun _ => Or.inr hp.le)
    simpa [Real.zero_rpow hp.ne'] using
      (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  obtain ⟨d,hd,hd'⟩ := ((ht.eventually (gt_mem_nhds hη)).and self_mem_nhdsWithin).exists
  change 0 < d at hd'
  refine ⟨1/d^2,fun t ht => ?_⟩
  rcases le_total |t| d with ha|ha
  · exact (Real.rpow_le_rpow (abs_nonneg _) ha hp.le).trans
      (le_add_of_le_of_nonneg hd.le (by positivity))
  refine (Real.rpow_le_one (abs_nonneg _) ht hp.le).trans
    (le_add_of_nonneg_of_le hη.le ?_)
  rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
  simpa only [sq_abs] using pow_le_pow_left₀ hd'.le ha 2

theorem mass_moment (hv : 1 ≤ v) (hg : 10^19 ≤ g) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g)))
    (p : ℝ) (hp : 0 < p) :
    Tendsto (fun L => ∑ σ : Perm L, law v g σ * |fraction (k L) σ - θminus v g|^p)
      atTop (𝓝 0) := by
  have hv' : 0 ≤ v := by linarith
  have hg' : 0 ≤ g := by linarith
  have hθ : θminus v g ∈ Set.Icc (0:ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun _ => tail_unit hv' hg' _ _)
  refine tendsto_order.2 ⟨fun _ hx => Eventually.of_forall fun L => hx.trans_le
    (sum_nonneg fun σ _ => mul_nonneg (law_nonneg hv' hg' σ)
      (Real.rpow_nonneg (abs_nonneg _) _)),?_⟩
  intro η hη
  obtain ⟨B,hb⟩ := pow_modulus p hp (half_pos hη)
  have hu := ((mean_square hv hg hk ht).const_mul B).const_add (η/2)
  rw [mul_zero,add_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds (half_lt_self hη))] with L hL
  refine lt_of_le_of_lt ?_ hL
  rw [← avg_scale,← avg_const hv' hg' (η/2) L,← avg_add]
  refine avg_mono hv' hg' (fun σ => hb _ ?_)
  obtain ⟨ha,hb'⟩ := fraction_unit (k L) σ
  exact abs_le.mpr ⟨by linarith [hθ.2],by linarith [hθ.1]⟩

end Sweep
