module

public import Sweep.Domination

/-! # Continuous extension of path expectations to zero repulsion -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


def block (v g : ℝ) (f : ∀ n, History L n → ℝ) (n : ℕ) :=
  ∑ h : History L n, mass v g h * f n h

variable (hv : 0 ≤ v) (hg : 0 ≤ g) (f : ∀ n, History L n → ℝ)
  (hf : ∀ n h, |f n h| ≤ 4^n)
include hv hg hf

theorem estimate (n : ℕ) : ‖block v g f n‖ ≤ majorant L v g n := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mass_nonneg hv hg _)]
  exact mul_le_mul_of_nonneg_left (hf _ _) (mass_nonneg hv hg _)

theorem block_summable : Summable (block v g f) :=
  Summable.of_norm_bounded (majorant_summable L hv hg) (estimate hv hg f hf)

theorem extend {F : ℝ → ℝ} (hc : ContinuousAt F g)
    (he : ∀ a, 0 < a → HasSum (block v a f) (F a)) : HasSum (block v g f) (F g) := by
  obtain ⟨u,hu,_,hb⟩ := control L hv hg
  have ht : Tendsto (fun a => ∑' n, block v a f n) (𝓝[>] g) (𝓝 (∑' n, block v g f n)) := by
    apply tendsto_tsum_of_dominated_convergence hu
    · intro n
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      exact tendsto_finsetSum _ fun h _ =>
        ((continuous_mass hv hg h).mul continuousAt_const).tendsto
    · filter_upwards [hb,self_mem_nhdsWithin] with a ha ha'
      exact fun n => (estimate hv (hg.trans (le_of_lt ha')) f hf n).trans (ha n)
  have h : (fun a => ∑' n, block v a f n) =ᶠ[𝓝[>] g] F := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (he a (hg.trans_lt ha)).tsum_eq
  have heq := tendsto_nhds_unique (ht.congr' h) (tendsto_nhdsWithin_of_tendsto_nhds hc)
  rw [← heq]
  exact (block_summable hv hg f hf).hasSum

omit hf in
theorem marginal (σ : Perm L) :
    HasSum (fun n => ∑ x : Config L, ∑ w : Word L n, mass v g (σ,x,w)) (law v g σ) := by
  let F : ∀ n, History L n → ℝ := fun _ h => if h.1 = σ then 1 else 0
  have hb (n) (h : History L n) : |F n h| ≤ 4^n := by
    unfold F
    split
    · rw [abs_one]; exact one_le_pow₀ (by norm_num)
    · rw [abs_zero]; positivity
  have hid (a : ℝ) : block v a F = fun n =>
      ∑ x : Config L, ∑ w : Word L n, mass v a (σ,x,w) := by
    funext n
    unfold block
    simp only [History,Fintype.sum_prod_type]
    rw [sum_eq_single σ]
    · simp [F]
    · intro τ _ ht
      simp [F,ht]
    · simp
  have he (a : ℝ) (ha : 0 < a) : HasSum (block v a F) (law v a σ) := by
    rw [hid,law_eq v ha]
    simp_rw [mass_eq v ha]
    exact Mott.mass_marginal L _ _ _
  have hc : ContinuousAt (fun a => law v a σ) g :=
    (continuous_seam v σ).continuousAt.div
      (continuousAt_const.mul (continuous_Z L v).continuousAt)
        (mul_pos (by positivity) (Z_pos L hv hg)).ne'
  rw [← hid]
  exact extend hv hg F hb hc he

omit hf in
theorem mass_sum (L : ℕ) :
    HasSum (fun n => ∑ h : History L n, mass v g h) 1 := by
  simp only [History,Fintype.sum_prod_type]
  rw [← law_total L hv hg]
  exact hasSum_sum fun σ _ => marginal hv hg σ

end Sweep
