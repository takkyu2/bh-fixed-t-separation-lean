module

public import Sweep.BandPiece

/-! # Combining displacement, missed cycles, boundary cycles and short returns -/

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


def mix (f : LocalTerm → ℝ) := 8 * f .shift + (4 * f .missed + 6 * f .fringe + 8 * f .hit)

theorem mix_mono {f g : LocalTerm → ℝ} (he : ∀ b, f b ≤ g b) : mix f ≤ mix g := by
  unfold mix
  gcongr <;> apply he

theorem mix_eval (W : Weighted Y) (f : Y → LocalTerm → ℝ) :
    W.eval (fun z => mix (f z)) = mix (fun b => W.eval fun z => f z b) := by
  simp only [mix,Weighted.eval_add,Weighted.eval_mul]

def subtotal (hk : 2 ≤ K) (cal : Calendar τ m d) (P : FilmBag L K n m) :=
  mix fun b => piece h hk cal b P

theorem subtotal_nn (hk : 2 ≤ K) (cal : Calendar τ m d) (P : FilmBag L K n m) :
    0 ≤ subtotal h hk cal P := by
  have he := mix_mono (f := fun _ => 0) (g := fun b => piece h hk cal b P)
    fun b => piece_nn h hk cal b P
  exact le_trans (by norm_num [mix]) he

include hj hh hz hv hv' ha hw hb hs in
theorem subtotal_bound (hk : 2 ≤ K) (cal : Calendar τ m d) :
    (filled H μ).eval (subtotal h hk cal) ≤ 26 * A.unitBill L m J a (elapsed n m t) := by
  unfold subtotal
  rw [mix_eval]
  refine (mix_mono (g := fun _ => A.unitBill L m J a (elapsed n m t)) (fun b =>
    piece_bound h H hj hh hz hv hv' ha hw hb hs hk cal b)).trans_eq ?_
  unfold mix
  ring

end Bands

end Mott.Spatial
