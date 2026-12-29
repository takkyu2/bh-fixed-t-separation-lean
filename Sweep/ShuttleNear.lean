module

public import Sweep.Shuttle

/-! # Pullback at nearest slots and the undiscounted residual at a root -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {z : ↥(P.bulk x.2)} {w' : ↥(Q.bulk y.2)}

namespace companions
variable (h : P.companions Q hl hm j t x y)
include h


theorem value (e : P.alongside Q hl hm j t x y z w') (i : Axis) :
    P.bring Q hl hm j t x i y z =
      Q.answer n i y.2 w' - Q.baseValue (Q.answer n i) y :=
  h.fitted.pair.value _ e

theorem nearest_price (hr : 3*j ≤ R) (hz : nearest (P.site x.2) (x.1+u) z)
    (he : separation 0 u + separation (x.1+u) (P.site x.2 z) ≤ j) (i : Axis) :
    |P.bring Q hl hm j t x i y z - Q.rise n i (mirror hl hm u) y| ≤
      Q.tiltAt n i (slid (mirror hl hm u) y) := by
  have hi : separation x.1 (x.1+u) = separation 0 u := by
    simpa only [add_zero] using distance_plus 0 u x.1
  obtain ⟨w,e⟩ := h.fitted.here z ((sep_triangle _ (x.1+u) _).trans (by rw [hi]; exact he))
  rw [h.value e,rise,originShift,sub_sub_sub_cancel_right]
  exact Q.near_tilt h.2.1.1 (h.fitted.near e hr he hz) i

theorem residue (hu : separation 0 u + 2 ≤ j) (i : Axis) :
    P.slotSum x (fun z => |balanceAt (P.network x.2) (P.bring Q hl hm j t x i y) z -
      P.drive x.2 i z|) u = Q.unpaid i (slid (mirror hl hm u) y) := by
  have hv : separation 0 u ≤ j := by omega
  rw [unpaid,ite_eq_left (show Q.regular (slid (mirror hl hm u) y).2 from h.2.1.1)]
  refine h.fitted.pair.sum (h.fitted.complete hv h.room) (h.fitted.whole hv h.room) ?_
  intro z hz w _ e
  have hh : distAt (P.site x.2) x.1 z + 2 ≤ j := by
    rw [distAt,(mem_filter.mp hz).2]
    simpa only [add_zero] using
      (Nat.add_le_add_right ((distance_plus 0 u x.1).le) 2).trans hu
  change |_ - _| = |Q.discountDebt n i y.2 w|
  rw [bring,h.anchor e hh,h.drive_eq e,discountDebt]

end companions

end Mott.Scene.Trial
