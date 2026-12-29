module

public import Sweep.TwinApprox
public import Sweep.PositiveMarks

/-! # Correlation bound for the cut-down tags, including nearby roots -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ}
  {x y : Site L}


def mismatch (m d j : ℕ) (β ε : ℝ) :=
  ε * doubleCost m d j + ε * localCost m d j * (compareCost m β + 1)

theorem mismatch_nn (m d j : ℕ) (β : ℝ) (he : 0 ≤ ε) : 0 ≤ mismatch m d j β ε := by
  have h₁ := qcost_pos (-((j+j:ℕ):ℤ))
  have h₂ := qcost_pos (-(j:ℤ))
  have h₃ := compareCost_pos m β
  unfold mismatch doubleCost localCost
  positivity

variable [NeZero K] [NeZero L] (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hr : 0 ≤ r) (hl : width R ≤ L) (hd : d ≤ R)
    (hh : |h| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (he : Real.exp (-(R:ℝ)) ≤ ε) (hs : sized L m (elapsed n m t) ε)
include H hr hl hd hh hz he hs

omit hr hl hd he [NeZero L] in
theorem ratio_center (a : ℤ) :
    (catalog (cubicGraph L) K n m).coeff (closedW (cubicRates L r) h t) excess univ a ≤
      compareCost m (elapsed n m t) *
      (catalog (cubicGraph L) K n m).coeff (closedW (cubicRates L r) h t) excess univ 0 := by
  obtain ⟨v,_,hv,hv',_⟩ := hs
  obtain ⟨X,Y,A,ha⟩ := H.regular hh hz (zero_lt_one.trans_le hv.1) hv'
  exact ha.ratio hv.2 hv.1 a

set_option maxHeartbeats 800000 in
theorem two_samples (k : ℕ) (x y : Site L) :
    let F := catalog (cubicGraph L) K n m
    let W := closedW (cubicRates L r) h t
    let G := fun a => F.marked W excess (-((k+1:ℕ):ℤ)) (sample a d k r t)
    F.marked W excess (-((k+1+(k+1):ℕ):ℤ))
       (fun Z => sample x d k r t Z * sample y d k r t Z) ≤
      G x * G y + mismatch m d (k+1) (elapsed n m t) ε +
      compareCost m (elapsed n m t) * flag (separation x y ≤ 2*R+1) := by
  intro F W G
  have hx (a : Site L) (Z : Finset (Film (Site L) K n m)) :=
    (sample_estimate hr H.step a d k Z).1
  have ha := ratio_center H hh hz hs
  have hp (a : Site L) : G a ∈ Set.Icc (0:ℝ) (compareCost m (elapsed n m t)) :=
    ⟨F.marked_pos (H.nonneg h) _ _ fun Z => (hx a Z).1,
      F.marked_unit (H.nonneg h) (ha _) fun Z => (hx a Z).2⟩
  by_cases hn : separation x y ≤ 2*R+1
  · rw [flag_one hn,mul_one]
    exact le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (hp x).1 (hp y).1)
      (mismatch_nn _ _ _ _ ((Real.exp_pos _).le.trans he)))
      (F.marked_unit (H.nonneg h) (ha _) (fun Z =>
        ((sample_product hr H.step x y d k).1 Z).2))
  rw [flag_zero hn,mul_zero,add_zero]
  have hl' : width d ≤ L := le_trans (by unfold width; omega : width d ≤ width R) hl
  exact from_product (hp x) (F.local_unit (H.nonneg h) (hx y))
    (single_sample H hr hh hz he hs x k hl') (single_sample H hr hh hz he hs y k hl')
    (twin_sample H hr hl hd hh hz he hs k (lt_of_not_ge hn))

end Mott.Tags

