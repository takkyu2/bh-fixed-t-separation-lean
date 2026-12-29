module

public import Sweep.BandLocal

/-! # A common spectral cost for the four local coefficient families -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain Patch Tags
open Wind.Scale Spray
variable {L a j : ℕ} [NeZero L] {η r R : ℝ}
  {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
  {s : X → Site L} {g : Axis → X → ℝ} {D : Switches ι X}
namespace Bands
variable {A : Bands} {F : ℕ} {Y : Type}
open Book
variable {τ : Type} [Fintype τ] [DecidableEq τ] {K n m p d : ℕ} [NeZero K]
  {cal : Calendar τ m d} (h : A.Fits L) {b : LocalTerm} {i : Axis} {o : Site L}

variable {J : ℕ} {w t v μ : ℝ} (H : Dilute (cubicGraph L) K n m (cubicRates L w) t)
  (hj : A.radius ≤ J) (hh : |μ| ≤ 1/8)
  (hz : chargeMean (cubicGraph L) K n m (cubicRates L w) t μ = 0)
  (hv : largeEnough m (elapsed n m t) v) (hv' : v^2 = Fintype.card (Site L))
  (ha : 0 < a) (hw : width (2*J+1) ≤ L) (hb : 2 * width (3*a+A.radius) ≤ L)
  (hs : 6 * (a:ℝ) ≤ A.R)


def price (A : Bands) (L m J a : ℕ) (β : ℝ) :=
  (2*A.cap)^2 * (4 * ((L^3:ℕ):ℝ) * Real.sqrt (cubeCost m A.radius J a β))

include hj hh hz hv hv' ha hw hb hs in
theorem price_bound (hk : 2 ≤ K) (cal : Calendar τ m d)
    (b : LocalTerm) (i : Axis) (o : Site L) :
    (filled H μ).eval (readPower h hk cal b i o) ≤ A.price L m J a (elapsed n m t) := by
  unfold readPower
  split
  · exact record_bound H hj hh hz hv hv' ha hw hb h.size hk cal (fun _ => scaled_unit _ _)
      _ _ hs
  rw [Weighted.eval_const,zero_mul]
  unfold price
  positivity

def piece (hk : 2 ≤ K) (cal : Calendar τ m d) (b : LocalTerm)
    (P : FilmBag L K n m) :=
  gather (A.lengthAt b) fun i o =>
    2 * readPower h hk cal b i o P + 2 * ((L^3:ℕ):ℝ) * A.fine L

theorem piece_nn (hk : 2 ≤ K) (cal : Calendar τ m d) (b : LocalTerm)
    (P : FilmBag L K n m) : 0 ≤ piece h hk cal b P :=
  gather_pos (fun i o => add_nonneg (mul_nonneg zero_le_two (readPower_nn h hk cal b i o P))
    (mul_nonneg (by positivity) h.fine_nn)) _

def unitBill (A : Bands) (L m J a : ℕ) (β : ℝ) :=
  3 * diffFactor A.reach * (2 * A.price L m J a β + 2 * ((L^3:ℕ):ℝ) * A.fine L)

include hj hh hz hv hv' ha hw hb hs in
theorem piece_bound (hk : 2 ≤ K) (cal : Calendar τ m d) (b : LocalTerm) :
    (filled H μ).eval (piece h hk cal b) ≤ A.unitBill L m J a (elapsed n m t) := by
  have hx := h.fine_nn
  have hp : 0 ≤ A.price L m J a (elapsed n m t) := by unfold price; positivity
  have he := reaches A b
  have hw' : width (A.lengthAt b) ≤ width A.reach := by unfold width; omega
  have hm : diffFactor (A.lengthAt b) ≤ diffFactor A.reach := by
    unfold diffFactor
    gcongr
  unfold piece
  rw [gather_eval]
  refine le_trans (gather_bound (b := 2 * A.price L m J a (elapsed n m t) +
      2 * ((L^3:ℕ):ℝ) * A.fine L) (by positivity) (length_le h b) ?_) ?_
  · intro i o
    rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_const,filled_total,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (price_bound h H hj hh hz hv hv' ha hw hb hs hk cal b i o) zero_le_two) le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)

end Bands

end Mott.Spatial
