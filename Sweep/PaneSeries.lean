module

public import Sweep.PaneRise

/-! # Summable interior current against a truncated corrector -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Patch
open scoped Fin.NatCast
variable {L b R j k l : ℕ} [NeZero L] [NeZero b]
  {u v : Site L} {c z d : ℝ} {f : Site L → ℝ}

open Scene Scene.Trial Weighted
variable {Ω : Type} {P : Weighted Ω} {J H : Ω → Site L → ℝ} {a : ℕ} [NeZero a]

variable {J' : Ω → Site L → ℝ} {I : ℕ → Ω → Site L → ℝ}


theorem reached (h : priced P J H (64*2^k) (scaleFee j k c)) (hc : 0 ≤ c)
    (hb : 2^k ≤ L) (hu : separation 0 u ≤ 12*2^k) :
    |smooth (2^k) (productAt P J H) u| ≤ 2400*(remaining j k*c) := by
  have hs := smooth_abs (f:=productAt P J H) (u:=u) hb
    (fun x hx => h.size (scaleFee_nn j k hc) ((sep_triangle _ u _).trans (by omega)))
  rw [Nat.cast_mul,mul_assoc,price_cancel] at hs
  rw [remaining_step,add_mul]
  have hh : 0 ≤ slopeScale j k * c := mul_nonneg (slopeScale_nn _ _) hc
  have ht : 0 ≤ remaining j (k+1) * c := mul_nonneg (remaining_nn _ _) hc
  push_cast at hs
  linarith only [hs,hh,ht]

theorem pane_series (hc : 0 ≤ c) (hb : 2^k ≤ L)
    (hi : ∀ l, I (l+1) = widen (2^l) (I l))
    (hp : ∀ l ≤ k, priced P (I l) H (64*2^k) (scaleFee j l c))
    (hu : separation 0 u ≤ 12*2^k) (hl : l ≤ k) :
    |smooth (2^k) (productAt P (I l) H) u| ≤ 2400*(remaining j l*c) := by
  induction hl using Nat.decreasingInduction with
  | self => exact reached (hp k le_rfl) hc hb hu
  | of_succ l hl ih =>
    have ha := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl
    rw [pow_succ'] at ha
    have he := (hp l (Nat.le_of_succ_le hl)).widen (scaleFee_nn _ _ hc) ha hb hu
    rw [← hi,price_cancel] at he
    have hh := abs_sub_le (smooth (2^k) (productAt P (I l) H) u)
      (smooth (2^k) (productAt P (I (l+1)) H) u) 0
    rw [sub_zero,sub_zero] at hh
    refine hh.trans ((add_le_add he ih).trans_eq ?_)
    rw [remaining_step j l,add_mul,mul_add]

end Mott.Spatial
