module

public import Sweep.WavePrice

/-! # Uniform dual bound and vanishing tail at fixed coupling and temperature -/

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


theorem dual_tail (hl : 2^l ≤ L) (i : Axis) :
    |P.pair (P.currentAt i l) F - P.pair (constantMode (P.current i)) F| ≤
      36*(remaining j l*c) := by
  have hlog : l ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hl
  have hpow := Nat.pow_log_le_self 2 (NeZero.ne L)
  clear hl
  induction hlog using Nat.decreasingInduction with
  | self =>
    have hu := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
    rw [pow_succ'] at hu
    refine (P.final_price h hp hs hf ht hc hh hpow hu i).trans ?_
    rw [remaining_step]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (remaining_nn _ _)) hc) (by norm_num)
  | of_succ l hl ih =>
    have hd := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl).trans hpow
    refine (abs_sub_le _ (P.pair (P.currentAt i (l+1)) F) _).trans
      ((add_le_add (P.double_price h hp hs hf ht hc hh hd i) ih).trans_eq ?_)
    rw [remaining_step j l,add_mul,mul_add]

theorem dual (i : Axis) :
    |P.pair (P.current i) F - P.pair (constantMode (P.current i)) F| ≤
      36*(remaining j 0*c) := by
  have he : (P.currentAt i 0 : Root τ L K n m d → ℝ) = P.current i := by
    funext x
    rw [currentAt,pow_zero,broad_one]
  simpa only [he] using
    P.dual_tail h hp hs hf ht hc hh (l:=0) (by rw [pow_zero]; exact NeZero.pos L) i

end Mott.Scene.Trial
