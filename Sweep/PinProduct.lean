module

public import Sweep.PinMarked
public import Sweep.MeshVariance

/-! # Removing the two spatial confinement indicators without a volume factor -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}


variable [NeZero K]

theorem below_root (hr : 0 ≤ r) (ht : 0 ≤ t) (d k : ℕ) (x : Site L)
    (Z : Finset (Film (Site L) K n m)) :
    let u := allowance (k+1) r (elapsed n m t)
    0 ≤ u * sample x d k r t Z ∧
      u * sample x d k r t Z ≤ rootedWeight x k r t Z ∧
      rootedWeight x k r t Z ≤ u ∧
      rootedWeight x k r t Z - u * sample x d k r t Z ≤ Real.exp (-(d:ℝ)) * u := by
  intro u
  have hp : 0 < u := allowance_pos _ _ _
  obtain ⟨ha,hb,hc,he⟩ := (film_paid hr ht x d (k+1) (loads Z)).diagonal
  have hh := free_cost hr ht x k n m
  unfold sample rootedWeight
  rw [mul_div_cancel₀ _ hp.ne']
  exact ⟨ha,hb,hc.trans hh,he.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)⟩

theorem drop_roots (hr : 0 ≤ r) (ht : 0 ≤ t) (d k : ℕ) (x y : Site L)
    (Z : Finset (Film (Site L) K n m)) :
    let u := allowance (k+1) r (elapsed n m t)
    |rootedWeight x k r t Z * rootedWeight y k r t Z -
      u^2 * (sample x d k r t Z * sample y d k r t Z)| ≤
      2 * Real.exp (-(d:ℝ)) * u^2 := by
  intro u
  obtain ⟨hx,hX,hx',hX'⟩ := below_root hr ht d k x Z
  obtain ⟨hy,hY,hy',hY'⟩ := below_root hr ht d k y Z
  have hu : 0 < u := allowance_pos _ _ _
  rw [sq u,mul_mul_mul_comm u u,abs_of_nonneg (sub_nonneg.mpr (mul_le_mul hX hY hy (hx.trans hX)))]
  have ha := mul_le_mul hX' hy' (hy.trans hY) (mul_nonneg (Real.exp_pos _).le hu.le)
  have hb := mul_le_mul hY' (hX.trans hx') hx (mul_nonneg (Real.exp_pos _).le hu.le)
  unfold u
  linarith only [ha,hb]

def tagGap (m d j : ℕ) (β ε : ℝ) :=
  2*Real.exp (-(d:ℝ))*compareCost m β + mismatch m d j β ε

variable [NeZero L] (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hr : 0 ≤ r) (hl : width R ≤ L) (hd : d ≤ R) (hh : |h| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (he : Real.exp (-(R:ℝ)) ≤ ε) (hs : sized L m (elapsed n m t) ε)
include H hr hl hd hh hz he hs

set_option maxHeartbeats 900000 in
theorem root_variance (k : ℕ) (x y : Site L) :
    let F := catalog (cubicGraph L) K n m
    let W := closedW (cubicRates L r) h t
    let B := elapsed n m t
    let V := fun a => F.marked W excess (-((k+1:ℕ):ℤ)) (rootedWeight a k r t)
    F.marked W excess (-((k+1+(k+1):ℕ):ℤ)) (rootedTwin x y k r t) ≤
      V x * V y + (allowance (k+1) r B)^2 *
        (tagGap m d (k+1) B ε + compareCost m B * flag (separation x y ≤ 2*R+1)) := by
  intro F W B V
  let a : ℤ := -((k+1:ℕ):ℤ)
  let b : ℤ := -((k+1+(k+1):ℕ):ℤ)
  let X := fun i => F.marked W excess a (sample i d k r t)
  let A := allowance (k+1) r B
  have hp := H.nonneg h
  have hu := F.marked_mono hp excess b (rootedTwin_le hr H.step x y k)
  have hx (i : Site L) : 0 ≤ A * X i :=
    mul_nonneg (allowance_pos _ _ _).le
      (F.marked_pos hp _ _ (fun Z => (sample_estimate hr H.step i d k Z).1.1))
  have hlow (i : Site L) : A * X i ≤ V i := by
    unfold X V
    rw [← F.marked_scale]
    exact F.marked_mono hp _ _ (fun Z => (below_root hr H.step d k i Z).2.1)
  have h₁ := F.marked_error hp (ratio_center H hh hz hs b)
    (by positivity : 0 ≤ 2 * Real.exp (-(d:ℝ)) * allowance (k+1) r B ^ 2)
    (drop_roots hr H.step d k x y)
  have h₂ := mul_le_mul (hlow x) (hlow y) (hx y) ((hx x).trans (hlow x))
  have h₃ := mul_le_mul_of_nonneg_left (two_samples H hr hl hd hh hz he hs k x y) (sq_nonneg A)
  unfold tagGap
  dsimp only [X,A,V,a,b,B,F,W] at *
  linarith only [hu,(abs_le.mp h₁).2,h₂,h₃]

end Mott.Tags
