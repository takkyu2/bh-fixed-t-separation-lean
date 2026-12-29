module

public import Sweep.WaveMean

/-! # Pairing bounds for a dyadic step and the last average over the full torus -/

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

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable (h : Season a p C m w j) (hp : P.paid n) (hs : P.spectrum p n) (hf : P.family C p n)

variable {F H : Root τ L K n m d → ℝ} {c : ℝ} (ht : P.tame F H)
    (hc : 0 ≤ c) (hh : (P.root n).eval H ≤ c^2)
include h hp hs hf ht hc hh


theorem double_price (hl : 2^(l+1) ≤ L) (i : Axis) :
    |P.pair (P.currentAt i l) F - P.pair (P.currentAt i (l+1)) F| ≤
      36*(slopeScale j l*c) := by
  rw [pow_succ'] at hl
  have hb : 2^l ≤ L := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hl
  have he : (P.currentAt i (l+1) : Root τ L K n m d → ℝ) = fun x =>
      (unif Corners).eval fun y => P.currentAt i l (slid (increment (2^l) L y) x) := by
    funext x
    unfold currentAt
    rw [pow_succ']
    exact broad_double _ _
  rw [he]
  exact P.averaging_move ht hc hh (slopeScale_nn j l) (P.joint h hp hs hf hb i)
    _ (unif_total _) _ (increment_length hl)

theorem final_price (hl : 2^l ≤ L) (hu : L ≤ 2*(2^l)) (i : Axis) :
    |P.pair (P.currentAt i l) F - P.pair (constantMode (P.current i)) F| ≤
      36*(slopeScale j l*c) := by
  have he : constantMode (n:=n) (P.current i) = fun x : Root τ L K n m d =>
      (unif (Site L)).eval fun y => P.currentAt i l (slid y x) := by
    funext x
    rw [mode_uniform]
    unfold currentAt
    rw [mode_broad]
  rw [he]
  exact P.averaging_move ht hc hh (slopeScale_nn j l) (P.joint h hp hs hf hl i)
    _ (unif_total _) id (fun y => (diameter_le 0 y).trans (by omega))

end Mott.Scene.Trial
