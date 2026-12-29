module

public import Sweep.ReserveWindow

/-! # Transfer from the product of the grand law and independent marks to fixed filling -/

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
  {D A : Finset (Site L)} (hD : 2 * #D ≤ Fintype.card (Site L))
  (ha : ∀ x ∈ A, ball x d ⊆ D)

def filled (H : Dilute (cubicGraph L) K n m (cubicRates L r) t) (h : ℝ) :=
  (catalog (cubicGraph L) K n m).zeroLaw (H.nonneg h) excess

omit [NeZero L] in
theorem filled_total (h : ℝ) : (filled H h).total = 1 := zero_total _ _ _

include hh hz hv hv' hD in
omit [NeZero L] in
theorem filled_transfer (hp : P.total = 1)
    (G : FilmBag L K n m × I → ℝ)
    (hg : (catalog (cubicGraph L) K n m).protectedOn univ (awayHoles K n (sheet m D))
      (fun Z => P.eval fun i => G (Z,i))) :
    ((filled H h).paired P |>.eval G)^2 ≤ reserveCost m (elapsed n m t) *
      ((grand H h).paired P |>.eval fun z => G z ^ 2) := by
  have h₁ : (sheet m D).image Prod.snd ⊆ D := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact (mem_product.mp ha).2
  have h₂ := (Nat.mul_le_mul_left 2 (card_le_card h₁)).trans hD
  have he := H.reserve_estimate hh hz hv hv' h₂ hg 0
  rw [Weighted.paired_eval,Weighted.paired_eval,filled,zero_eval]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (reserveCost_pos _ _).le)
  unfold grand
  rw [← grand_eval _ (H.nonneg h)]
  exact Weighted.eval_mono _ fun Z _ => P.square_mean hp (fun i => G (Z,i))

include hh hz hv hv' hD ha hd in
theorem filled_bias (hp : P.total = 1) (hu : Reads P d U) (hs : Separate P d U)
    (hw : width (2*R+1) ≤ L) {b : Site L → ℝ} (hb : ∀ x, |b x| ≤ 1) :
    let W := (grand H h).paired P
    let Z := (filled H h).paired P
    (Z.eval (blockSum W U A b))^2 ≤ reserveCost m (elapsed n m t) * pairBound m d R #A := by
  intro W Z
  refine (filled_transfer H hh hz hv hv' hD hp (blockSum W U A b)
    (hu.protected_sum ha W b id)).trans ?_
  exact mul_le_mul_of_nonneg_left (grand_window H hd hh hp hu hs hw A hb)
    (reserveCost_pos _ _).le

end Mott.Spatial
