module

public import Sweep.ShuttleSize

/-! # Exact transfer of the local work to a common list of slots -/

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


theorem anchor_sum (P : Trial cal s r w a L K) (hx : P.regular x.2)
    (u v : Site L) (i : Axis) :
    P.anchored (P.answer n i) i u v x =
      P.slotSum x (fun z =>
        P.drive x.2 i z * (P.answer n i x.2 z - P.baseValue (P.answer n i) (slid v x))) u := by
  rw [anchored,P.line_at hx,density,ite_eq_left (show P.regular (slid u x).2 from hx)]
  change (∑ z ∈ univ.filter (fun z => P.site x.2 z = x.1+u), P.answer n i x.2 z * P.drive x.2 i z)
    - _ = _
  unfold slotSum collectAt
  rw [sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

namespace companions
variable (h : P.companions Q hl hm j t x y)
include h

theorem carried (hu : separation 0 u ≤ j) (v : Site L) (i : Axis) :
    P.slotSum x (fun z => P.drive x.2 i z *
      (P.bring Q hl hm j t x i y z - Q.rise n i (mirror hl hm v) y)) u =
    Q.anchored (Q.answer n i) i (mirror hl hm u) (mirror hl hm v) y := by
  rw [Q.anchor_sum h.2.1.1]
  refine h.fitted.sum hu h.room ?_
  intro z w e
  rw [h.drive_eq e,h.value e,rise,originShift,sub_sub_sub_cancel_right]

theorem task [NeZero b] (hu : separation 0 u + 9*b ≤ j) (i : Axis) :
    (unif (Trio b)).eval (fun l =>
      P.slotSum x (fun z => P.drive x.2 i z *
        (P.bring Q hl hm j t x i y z - Q.rise n i (mirror hl hm u) y)) (u+hop L l)) =
      Q.taskAt (Q.answer n i) i b (mirror hl hm u) y := by
  have hR := h.room
  have hb : b ≤ L := by unfold width at hl; omega
  refine eval_congr _ fun l _ => ?_
  have hh := (extend_distance u _).trans ((Nat.add_le_add le_rfl (hop_span hb l)).trans hu)
  rw [h.carried hh,mirror_hop hl hm (hu.trans hR)]

end companions

end Mott.Scene.Trial
