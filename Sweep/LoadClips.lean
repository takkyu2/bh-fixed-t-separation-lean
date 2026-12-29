module

public import Sweep.LoadClip

/-! # Controlling the covariance of two bounded probes including nearby roots -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}


variable [NeZero K] [NeZero L]
  {f : Site L → Finset (Film (Site L) K n m) → ℝ}
  (hf : ∀ x, (catalog (cubicGraph L) K n m).Local (sheet m (ball x d)) (f x))
include hf

variable (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hl : width R ≤ L) (hd : d ≤ R)
    (hh : |h| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (he : Real.exp (-(R:ℝ)) ≤ ε) (hs : sized L m (elapsed n m t) ε)
include H hl hd hh hz he hs

set_option maxHeartbeats 800000 in
theorem two_clips (k : ℕ) (x y : Site L) :
    let F := catalog (cubicGraph L) K n m
    let W := closedW (cubicRates L r) h t
    let G := fun a => F.marked W excess (-((k:ℕ):ℤ)) (f a)
    F.marked W excess (-((k+(k):ℕ):ℤ))
       (fun Z => f x Z * f y Z) ≤
      G x * G y + mismatch m d (k) (elapsed n m t) ε +
      compareCost m (elapsed n m t) * flag (separation x y ≤ 2*R+1) := by
  intro F W G
  have hx (a : Site L) (Z : Finset (Film (Site L) K n m)) :=
    (hf a).1 Z
  have ha := ratio_center H hh hz hs
  have hp (a : Site L) : G a ∈ Set.Icc (0:ℝ) (compareCost m (elapsed n m t)) :=
    ⟨F.marked_pos (H.nonneg h) _ _ fun Z => (hx a Z).1,
      F.marked_unit (H.nonneg h) (ha _) fun Z => (hx a Z).2⟩
  by_cases hn : separation x y ≤ 2*R+1
  · rw [flag_one hn,mul_one]
    exact le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (hp x).1 (hp y).1)
      (mismatch_nn _ _ _ _ ((Real.exp_pos _).le.trans he)))
      (F.marked_unit (H.nonneg h) (ha _) (fun Z =>
        ((clips_product hf x y).1 Z).2))
  rw [flag_zero hn,mul_zero,add_zero]
  have hl' : width d ≤ L := le_trans (by unfold width; omega : width d ≤ width R) hl
  exact from_product (hp x) (F.local_unit (H.nonneg h) (hx y))
    (single_clip hf H hh hz he hs x k hl') (single_clip hf H hh hz he hs y k hl')
    (twin_clip hf H hl hd hh hz he hs k (lt_of_not_ge hn))

end Mott.Tags
