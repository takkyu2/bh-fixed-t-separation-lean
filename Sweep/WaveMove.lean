module

public import Sweep.WaveMetric

/-! # Transport estimate across a bounded family of displacements -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {J F H G : Root τ L K n m d → ℝ} {z c δ : ℝ}

variable (ht : P.tame F H) (hc : 0 ≤ c) (hh : (P.root n).eval H ≤ c^2)
  (hd : 0 ≤ δ) (hj : ∀ v, P.pairedPower J v * (b:ℝ)^2 ≤ δ^2)


include ht hc hh hd hj

omit [NeZero b] in
theorem unit_move (u v : Site L) (hu : separation u v ≤ 1) :
    |P.against J F u - P.against J F v| * b ≤ 2*(δ*c) := by
  rw [two_mul,against,against,pair,pair,← Weighted.eval_sub]
  refine (mul_le_mul_of_nonneg_right (Weighted.abs_eval _ _) (by positivity)).trans ?_
  refine le_trans ?_ (add_le_add (P.price_shift ht.1 hc hd hh (hj u))
    (P.price_shift ht.1 hc hd hh (hj v)))
  rw [← add_mul,← Weighted.eval_add]
  refine mul_le_mul_of_nonneg_right ((P.root n).eval_mono fun x _ => ?_) (by positivity)
  rw [← mul_add]
  exact split_step (mul_nonneg (P.weight_nn _) (ht.1 _))
    (mul_nonneg (P.weight_nn _) (ht.1 _)) (ht.2 _ _ _ ((distance_plus u v x.1).trans_le hu))

theorem averaging_move {Y : Type} (Q : Weighted Y) (hq : Q.total = 1)
    (w : Y → Site L) (hw : ∀ y, separation 0 (w y) ≤ 18*b) :
    |P.pair J F - P.pair (fun x => Q.eval (fun y => J (slid (w y) x))) F| ≤ 36*(δ*c) := by
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hx : P.pair (fun x => Q.eval (fun y => J (slid (w y) x))) F =
      Q.eval (fun y => P.against J F (-(w y))) := by
    unfold pair
    simp only [← Weighted.eval_right]
    rw [Weighted.eval_swap]
    exact Q.eval_congr fun y _ => P.move_test J F (w y)
  rw [hx,← P.pair_zero,← Q.const_eval hq (P.against J F 0),← Q.eval_sub]
  refine Q.abs_upper hq fun y _ => ?_
  apply le_of_mul_le_mul_right _ hb
  have hu := walk_bound (P.against J F) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (mul_nonneg hd hc)) hb.le (P.unit_move ht hc hh hd hj) 0 (-(w y)) (18*b)
    ((negative_length _).trans_le (hw y))
  exact hu.trans_eq (by push_cast; ring)

end Mott.Scene.Trial
