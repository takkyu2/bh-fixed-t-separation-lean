module

public import Sweep.TwinBalls

/-! # Local canonical errors for one or two specified equal lengths -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ}
  {x y : Site L}


def doubleCost (m d j : ℕ) :=
  (2:ℝ)^(2*((m+1)*(width d)^3)) * (qcost (-((j+j:ℕ):ℤ)) * Real.exp d)

def ballMean (K n m : ℕ) [NeZero K] (x : Site L) (R d k : ℕ) (r t h : ℝ) :=
  (catalog (cubicGraph L) K n m).localMean (closedW (cubicRates L r) h t)
    (sheet m (ball x R)) (sample x d k r t)

variable [NeZero K] [NeZero L] (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hr : 0 ≤ r) (hl : width R ≤ L) (hd : d ≤ R)
    (hh : |h| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (he : Real.exp (-(R:ℝ)) ≤ ε) (hs : sized L m (elapsed n m t) ε)
include H hr hl hd hh hz he hs

omit hd hl in
theorem single_sample (x : Site L) (k : ℕ) (hl' : width d ≤ L) :
    |(catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h t)
      excess (-((k+1:ℕ):ℤ)) (sample x d k r t) - ballMean K n m x R d k r t h| ≤
      ε * localCost m d (k+1) := by
  obtain ⟨v,u,hv,hv',hu,hu',hb⟩ := hs
  have ha : Close.anchored (radius x) d (sheet m (ball x d)) := by
    intro c hc
    exact Nat.cast_le.mpr (mem_ball.mp (mem_product.mp hc).2)
  have hw : 0 ≤ ε := (Real.exp_pos _).le.trans he
  have hg := H.local_fixed hh hh (radial x) (fun _ => Nat.cast_nonneg _)
    (D := sheet m (ball x R)) (fun a ha => mem_product.mpr
      ⟨mem_univ _,mem_ball.mpr (Nat.cast_le.mp ha)⟩)
    (by simpa using hw) he (Nat.cast_nonneg _) ha (sample_local hr H.step x d k)
    hz hv hv' hu hu' hb (-((k+1:ℕ):ℤ))
  refine hg.trans ?_
  rw [localCost,← mul_assoc ε ((2:ℝ)^((m+1)*(width d)^3))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ball_count hl' x m)) hw)
    (mul_pos (qcost_pos _) (Real.exp_pos _)).le

set_option maxHeartbeats 900000 in
theorem twin_sample (k : ℕ) (hf : 2*R+1 < separation x y) :
    |(catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h t)
      excess (-((k+1+(k+1):ℕ):ℤ)) (fun Z => sample x d k r t Z * sample y d k r t Z) -
      ballMean K n m x R d k r t h * ballMean K n m y R d k r t h| ≤
      ε * doubleCost m d (k+1) := by
  obtain ⟨v,u,hv,hv',hu,hu',hb⟩ := hs
  have ha : Close.anchored (eitherRadius x y) d (sheet m (ball x d) ∪ sheet m (ball y d)) := by
    intro c hc
    rcases mem_union.mp hc with hx|hy
    · exact min_le_of_left_le (Nat.cast_le.mpr (mem_ball.mp (mem_product.mp hx).2))
    exact min_le_of_right_le (Nat.cast_le.mpr (mem_ball.mp (mem_product.mp hy).2))
  have hc (a : Cell (Site L) m) (ha : eitherRadius x y a ≤ R) :
      a ∈ sheet m (ball x R) ∪ sheet m (ball y R) := by
    rcases min_le_iff.mp ha with hx|hy
    · exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,mem_ball.mpr (Nat.cast_le.mp hx)⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_ball.mpr (Nat.cast_le.mp hy)⟩)
  have hw : 0 ≤ ε := (Real.exp_pos _).le.trans he
  have hg := H.local_fixed hh hh (either_radial x y)
    (fun _ => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hc
    (by simpa using hw) he (Nat.cast_nonneg _) ha (sample_product hr H.step x y d k)
    hz hv hv' hu hu' hb (-((k+1+(k+1):ℕ):ℤ))
  rw [apart_mean (catalog (cubicGraph L) K n m) (separated hf m) (sample_local hr H.step x d k)
    (sample_local hr H.step y d k) (narrow_sheet _ _ hd) (narrow_sheet _ _ hd)] at hg
  refine hg.trans ?_
  have hl' : width d ≤ L := le_trans (by unfold width; omega : width d ≤ width R) hl
  have hcard := (card_union_le (sheet m (ball x d)) (sheet m (ball y d))).trans
    (Nat.add_le_add (ball_count hl' x m) (ball_count hl' y m))
  rw [doubleCost,← mul_assoc ε ((2:ℝ)^(2*((m+1)*(width d)^3))),two_mul ((m+1)*(width d)^3)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard) hw)
    (mul_pos (qcost_pos _) (Real.exp_pos _)).le

end Mott.Tags

