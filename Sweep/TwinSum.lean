module

public import Sweep.TwinEstimate
public import Mott.Retained

/-! # Averaging the near-pair and separated-pair errors over all starting sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ}
  {x y : Site L}


theorem ball_sum [NeZero L] (hw : width R ≤ L) (x : Site L) :
    ∑ y, flag (separation x y ≤ R) ≤ (width R:ℝ)^3 := by
  have hh : (ball x R).card ≤ (width R)^3 := by
    simpa only [sheet,card_product,card_univ,Fintype.card_fin,zero_add,one_mul]
      using ball_count hw x 0
  have h' : ∑ y, flag (separation x y ≤ R) = ((ball x R).card:ℝ) := by
    rw [Atlas.flag_count]; rfl
  rw [h']; exact_mod_cast hh

def sampled (d k : ℕ) (r t : ℝ) [NeZero K] (Z : Finset (Film (Site L) K n m)) :=
  ∑ x : Site L, sample x d k r t Z

def boundaryCost (L m R : ℕ) (β : ℝ) :=
  compareCost m β * (width (2*R+1):ℝ)^3 / ((L^3:ℕ):ℝ)

variable [NeZero K] [NeZero L] (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hr : 0 ≤ r) (hl : width R ≤ L) (hd : d ≤ R)
    (hh : |h| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (he : Real.exp (-(R:ℝ)) ≤ ε) (hs : sized L m (elapsed n m t) ε)
include H hr hl hd hh hz he hs

omit H hr hl hd hh hz he hs [NeZero K] in
theorem sum_two (hw : width (2*R+1) ≤ L)
    (f : Site L → Site L → ℝ) (g : Site L → ℝ) (H₁ c : ℝ) (hp : 0 ≤ c)
    (hf : ∀ x y, f x y ≤ g x * g y + H₁ + c * flag (separation x y ≤ 2*R+1)) :
    ∑ x, ∑ y, f x y ≤ (∑ x, g x)^2 +
      ((L^3:ℕ):ℝ)^2 * (H₁ + c * (width (2*R+1):ℝ)^3 / ((L^3:ℕ):ℝ)) := by
  let b := fun (x y : Site L) => flag (separation x y ≤ 2*R+1)
  have hn : ∑ x, ∑ y, c * b x y ≤ ((L^3:ℕ):ℝ) * (c * (width (2*R+1):ℝ)^3) := by
    refine (sum_le_sum (g := fun _ => c * (width (2*R+1):ℝ)^3) ?_).trans_eq
      (by rw [sum_const,card_univ,site_card,nsmul_eq_mul])
    intro x _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ball_sum hw x) hp
  refine (sum_le_sum (g := fun x => ∑ y, (g x * g y + H₁ + c*b x y))
    (fun x _ => sum_le_sum fun y _ => hf x y)).trans ?_
  simp only [sum_add_distrib]
  refine (add_le_add_right hn _).trans_eq ?_
  simp only [sum_const,card_univ,site_card,nsmul_eq_mul,← mul_sum,← sum_mul]
  have ht : ((L^3:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne L))
  field_simp
  ring

set_option maxHeartbeats 500000 in
theorem twin_sum (hw : width (2*R+1) ≤ L) (k : ℕ) :
    let F := catalog (cubicGraph L) K n m
    let W := closedW (cubicRates L r) h t
    F.marked W excess (-((k+1+(k+1):ℕ):ℤ)) (fun Z => (sampled d k r t Z)^2) ≤
      (F.marked W excess (-((k+1:ℕ):ℤ)) (sampled d k r t))^2 +
      ((L^3:ℕ):ℝ)^2 * (mismatch m d (k+1) (elapsed n m t) ε + boundaryCost L m R (elapsed n m t)) := by
  intro F W
  have hu := sum_two hw
    (fun x y => F.marked W excess (-((k+1+(k+1):ℕ):ℤ))
      (fun Z => sample x d k r t Z * sample y d k r t Z))
    (fun x => F.marked W excess (-((k+1:ℕ):ℤ)) (sample x d k r t))
    (mismatch m d (k+1) (elapsed n m t) ε) (compareCost m (elapsed n m t))
    (compareCost_pos _ _).le
    (two_samples H hr hl hd hh hz he hs k)
  unfold sampled
  rw [F.marked_square W excess _ (fun x => sample x d k r t),
    F.marked_sum W excess _ (fun x => sample x d k r t)]
  exact hu

end Mott.Tags

