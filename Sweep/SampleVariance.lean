module

public import Sweep.SampleDrop

/-! # A full-mesh second moment estimate after restoring the tags -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ}
  {x y : Site L}


theorem on_restoring {T X S U A C M D V : ℝ} (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hx' : A*X ≤ S)
    (ht : T ≤ U) (he : |U-A^2*M| ≤ 2*D*A^2*V^2*C)
    {J : ℝ} (hm : M ≤ X^2 + V^2*J) :
    T ≤ S^2 + V^2 * A^2 * (2*D*C+J) := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg ha hx) hx' 2
  have h₂ := mul_le_mul_of_nonneg_left hm (sq_nonneg A)
  linarith only [ht,h₁,h₂,(abs_le.mp he).2]

def pairCost (m L d R j : ℕ) (β ε : ℝ) :=
  2*Real.exp (-(d:ℝ))*compareCost m β +
    (mismatch m d j β ε + boundaryCost L m R β)

theorem pairCost_nn (m L d R j : ℕ) (β : ℝ) (he : 0 ≤ ε) :
    0 ≤ pairCost m L d R j β ε := by
  have hc := compareCost_pos m β
  have hp := mismatch_nn m d j β he
  unfold pairCost boundaryCost
  positivity

variable [NeZero K] [NeZero L] (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hr : 0 ≤ r) (hl : width R ≤ L) (hd : d ≤ R)
    (hh : |h| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (he : Real.exp (-(R:ℝ)) ≤ ε) (hs : sized L m (elapsed n m t) ε)
include H hr hl hd hh hz he hs

set_option maxHeartbeats 900000 in
theorem tag_variance (hw : width (2*R+1) ≤ L) (k : ℕ) :
    let F := catalog (cubicGraph L) K n m
    let W := closedW (cubicRates L r) h t
    let B := elapsed n m t
    F.marked W excess (-((k+1+(k+1):ℕ):ℤ)) (twinned (k+1) (cubicRates L r) t) ≤
      (F.marked W excess (-((k+1:ℕ):ℤ)) (tagged (k+1) (cubicRates L r) t))^2 +
      ((L^3:ℕ):ℝ)^2 * (allowance (k+1) r B)^2 * pairCost m L d R (k+1) B ε := by
  intro F W B
  let X := sampled (K := K) (L := L) (n := n) (m := m) d k r t
  let T := tagged (K := K) (n := n) (m := m) (k+1) (cubicRates L r) t
  let U := fun Z => (T Z)^2
  let a : ℤ := -((k+1:ℕ):ℤ)
  let b : ℤ := -((k+1+(k+1):ℕ):ℤ)
  have hp := H.nonneg h
  have hu := F.marked_mono hp excess b (fun Z => twinned_le (rates_nn hr) H.step (k+1) Z)
  have hx : 0 ≤ F.marked W excess a X :=
    F.marked_pos hp _ _ (fun Z => sum_nonneg fun x _ =>
      (sample_estimate hr H.step x d k Z).1.1)
  have ha := allowance_pos (k+1) r B
  have hlow : allowance (k+1) r B * F.marked W excess a X ≤ F.marked W excess a T := by
    rw [← F.marked_scale]
    exact F.marked_mono hp _ _ (fun Z => (below_tag hr H.step d k Z).2.1)
  have h₁ := F.marked_error hp (ratio_center H hh hz hs b)
    (f := U) (g := fun Z => (X Z)^2) (b := allowance (k+1) r B ^ 2)
    (by positivity : 0 ≤ 2 * Real.exp (-(d:ℝ)) * allowance (k+1) r B ^ 2 * ((L^3:ℕ):ℝ)^2)
    (drop_square hr H.step d k)
  exact on_restoring hx ha.le hlow hu h₁ (twin_sum H hr hl hd hh hz he hs hw k)

end Mott.Tags

