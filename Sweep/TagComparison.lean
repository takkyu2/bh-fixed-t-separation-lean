module

public import Sweep.TagCosts

/-! # The charged canonical average and the common reference gas -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch
variable {R L k n m d K : ℕ} [NeZero L] {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site (width R)) k}

open Catalogue
variable {h' ε : ℝ}

def sized (L m : ℕ) (β ε : ℝ) :=
  ∃ v u : ℝ, largeEnough m β v ∧ v^2 = Fintype.card (Site L) ∧ 0 < u ∧ u^2 = v ∧
    Weighted.slopeCost (comparisonScale m β) / u ≤ ε

variable [NeZero K] (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hr : 0 ≤ r) (hl : width R ≤ L) (hd : d ≤ R)
    (hh : |h| ≤ 1/8) (hh' : |h'| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (hc : elapsed n m t * |h-h'| ≤ ε) (he : Real.exp (-(R:ℝ)) ≤ ε)
    (hs : sized L m (elapsed n m t) ε)
include H hr hl hd hh hh' hz hc he hs

theorem sampled_bound (k : ℕ) (x : Site L) :
    |(catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h t) excess
       (-((k+1:ℕ):ℤ)) (sample x d k r t) - cubeMean K n m R d k r t h'| ≤
       ε * localCost m d (k+1) := by
  obtain ⟨v,u,hv,hv',hu,hu',hb⟩ := hs
  have ha : Close.anchored (radius x) d (sheet m (ball x d)) := by
    intro c h
    exact Nat.cast_le.mpr (mem_ball.mp (mem_product.mp h).2)
  have hg := H.local_fixed hh hh' (radial x) (fun _ => Nat.cast_nonneg _) (cover_cells hl x)
    hc he (Nat.cast_nonneg _) ha (sample_local hr H.step x d k) hz hv hv' hu hu' hb (-((k+1:ℕ):ℤ))
  rw [on_cube hl hd] at hg
  refine hg.trans ?_
  rw [localCost,← mul_assoc ε ((2:ℝ)^((m+1)*(width d)^3))]
  have hm : width d ≤ L := le_trans (by unfold width; omega : width d ≤ width R) hl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ball_count hm x m)) ((Real.exp_pos _).le.trans he))
    (mul_pos (qcost_pos _) (Real.exp_pos _)).le

theorem root_bound (k : ℕ) (x : Site L) :
    |field (k+1) (elapsed n m t) h *
      (catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h t) excess
        (-((k+1:ℕ):ℤ)) (rootedWeight x k r t) -
      field (k+1) (elapsed n m t) h' * allowance (k+1) r (elapsed n m t) *
        cubeMean K n m R d k r t h'| ≤ budget (k+1) m d r (elapsed n m t) ε := by
  refine budget_bound (by linarith [H.beta]) hh hh' hc ?_
    (sampled_bound H hr hl hd hh hh' hz hc he hs k x) ?_
  · obtain ⟨v,_,hv,hv',_⟩ := hs
    obtain ⟨X,Y,a,ha⟩ := H.regular hh hz (zero_lt_one.trans_le hv.1) hv'
    exact marked_error _ (H.nonneg h) (ha.ratio hv.2 hv.1 _)
      (mul_pos (Real.exp_pos _) (allowance_pos _ _ _)).le
      (fun A => (sample_estimate hr H.step x d k A).2)
  rw [← on_cube hl hd x]
  exact local_bound_one _ (H.nonneg _) (fun A => (sample_estimate hr H.step x d k A).1)

end Mott.Tags

