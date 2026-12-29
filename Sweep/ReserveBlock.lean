module

public import Sweep.ReserveJoint

/-! # Fluctuations of bounded local fields and the change of a single site mean -/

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

omit [NeZero L] in
theorem block_abs {X : Type} {W : Weighted X} (hw : W.total = 1)
    {u : Site L → X → ℝ} (hu : ∀ x z, z ∈ W.dom → u x z ∈ Set.Icc (0:ℝ) 1)
    (A : Finset (Site L)) {b : Site L → ℝ} (hb : ∀ x, |b x| ≤ 1)
    {z : X} (hz' : z ∈ W.dom) :
    |blockSum W u A b z| ≤ #A := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp))
  intro x _
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hb x)).trans ?_
  have he : 0 ≤ W.eval (u x) := W.eval_nonneg fun i hi => (hu x i hi).1
  have hs : W.eval (u x) ≤ 1 := W.eval_upper hw fun i hi => (hu x i hi).2
  rw [abs_le]
  constructor <;> linarith only [he,hs,(hu x z hz').1,(hu x z hz').2]

include hh hz hv hv' hD ha hd in
theorem filled_block (hp : P.total = 1) (hu : Reads P d U) (hs : Separate P d U)
    (hw : width (2*R+1) ≤ L) {b : Site L → ℝ} (hb : ∀ x, |b x| ≤ 1) :
    let W := (grand H h).paired P
    let Z := (filled H h).paired P
    (Z.eval (fun z => blockSum W U A b z ^ 2))^2 ≤
      reserveCost m (elapsed n m t) * ((#A:ℝ)^2 * pairBound m d R #A) := by
  intro W Z
  refine (filled_transfer H hh hz hv hv' hD hp (fun z => blockSum W U A b z ^ 2)
    (hu.protected_sum ha W b (· ^ 2))).trans (mul_le_mul_of_nonneg_left ?_
      (reserveCost_pos _ _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (grand_window H hd hh hp hu hs hw A hb)
    (sq_nonneg (#A:ℝ)))
  rw [← Weighted.eval_mul]
  refine W.eval_mono fun z hz' => ?_
  have hc := block_abs (W := W) (Weighted.paired_total _ (grand_total' H _) hp)
    (u := U) (fun x => hu.bounds x) A hb hz'
  rw [sq (blockSum W U A b z ^ 2)]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hc.trans (le_abs_self _))) (sq_nonneg _)

include hh hz hv hv' hD ha hd in
theorem filled_single (hp : P.total = 1) (hu : Reads P d U) (hs : Separate P d U)
    (hw : width (2*R+1) ≤ L) (c : ℝ)
    (hc : ∀ x ∈ A, ((filled H h).paired P).eval (U x) - ((grand H h).paired P).eval (U x) = c) :
    ((#A:ℝ) * c)^2 ≤ reserveCost m (elapsed n m t) * pairBound m d R #A := by
  have he := filled_bias H hd hh hz hv hv' hD ha hp hu hs hw
    (b := fun _ => 1) (fun _ => le_of_eq abs_one)
  have ht := Weighted.paired_total _ (filled_total H h) hp
  unfold blockSum at he
  simp only [one_mul,Weighted.eval_sum,Weighted.eval_sub,Weighted.eval_const,ht,
    mul_one] at he
  rw [sum_congr rfl hc,sum_const,nsmul_eq_mul] at he
  exact he

end Mott.Spatial
