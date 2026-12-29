module

public import Sweep.ReserveCube

/-! # Canonical fluctuations of translated cube averages with no volume factor -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Catalogue Tags
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ} {x y : Site L}
variable [NeZero K] [NeZero L]
  {f g : Finset (Film (Site L) K n m) → ℝ}
  (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
  (hl : width d ≤ L) (hd : d ≤ R) (hh : |h| ≤ 1/8)


variable {I : Type} {P : Weighted I} {U : Site L → FilmBag L K n m × I → ℝ}
variable {v : ℝ} (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
  (hv : largeEnough m (elapsed n m t) v) (hv' : v^2 = Fintype.card (Site L))
  {a : ℕ} (ha : 0 < a) (hw : width (2*R+1) ≤ L) (hb : 2 * width (3*a+d) ≤ L)

def smooth (a : ℕ) (f : Site L → ℝ) (x : Site L) :=
  (unif (Site a)).eval fun u => f (x + offset L u)

def cubeCost (m d R a : ℕ) (β : ℝ) :=
  reserveCost m β * ((width (2*R+1):ℝ)^3 / ((a^3:ℕ):ℝ) + 3 * pairSlack m d R)

theorem cubeCost_nonneg (m d R a : ℕ) (β : ℝ) : 0 ≤ cubeCost m d R a β := by
  have := reserveCost_pos m β
  have hs := pairSlack_pos m d R
  unfold cubeCost
  positivity

theorem smooth_block {X : Type} (W : Weighted X) (u : Site L → X → ℝ)
    (hs : a ≤ L) (x : Site L) (z : X) :
    smooth a (fun y => u y z - W.eval (u y)) x =
      blockSum W u (cube x a) (fun _ => 1) z / ((a^3:ℕ):ℝ) := by
  rw [smooth,unif_eval,site_card,blockSum,cube,sum_image (offset_inj hs x).injOn]
  simp only [one_mul]

include ha in
theorem price_identity (m d R : ℕ) (β : ℝ) :
    reserveCost m β * pairBound m d R (a^3) =
      cubeCost m d R a β * ((a^3:ℕ):ℝ)^2 := by
  unfold cubeCost pairBound
  field_simp

include hh hz hv hv' hd ha hw hb in
theorem filled_smooth (hp : P.total = 1) (hu : Reads P d U) (hs : Separate P d U)
    (x : Site L) :
    let W := (grand H h).paired P
    let Z := (filled H h).paired P
    (Z.eval (fun z => smooth a (fun y => U y z - W.eval (U y)) x ^ 2))^2 ≤
      cubeCost m d R a (elapsed n m t) := by
  intro W Z
  have hal : a ≤ L := by unfold width at hb; omega
  obtain ⟨hd',ht⟩ := cube_sheet hb x
  have hh' := filled_block H hd hh hz hv hv' hd' ht hp hu hs hw
    (b := fun _ => 1) (fun _ => le_of_eq abs_one)
  rw [cube_card hal,mul_left_comm,price_identity ha] at hh'
  simp only [smooth_block W U hal,div_pow,Weighted.eval_div]
  rw [div_le_iff₀ (by positivity)]
  exact hh'.trans_eq (by ring)

include hh hz hv hv' hd ha hw hb in
theorem filled_change (hp : P.total = 1) (hu : Reads P d U) (hs : Separate P d U)
    (c : ℝ)
    (hc : ∀ x, ((filled H h).paired P).eval (U x) - ((grand H h).paired P).eval (U x) = c) :
    c^2 ≤ cubeCost m d R a (elapsed n m t) := by
  have hal : a ≤ L := by unfold width at hb; omega
  obtain ⟨hd',ht⟩ := cube_sheet hb (0 : Site L)
  have he := filled_single H hd hh hz hv hv' hd' ht hp hu hs hw c (fun x _ => hc x)
  rw [cube_card hal,price_identity ha,mul_pow,mul_comm (cubeCost _ _ _ _ _)] at he
  exact le_of_mul_le_mul_left he (by positivity)

end Mott.Spatial
