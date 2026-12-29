module

public import Sweep.ShuttleNear

/-! # Summing anchored deviations over a fiber of variable multiplicity -/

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


theorem deviation (hu : separation 0 u ≤ j) (i : Axis) (c : ℝ) :
    P.slotSum x (fun z => |P.bring Q hl hm j t x i y z - c|) u ≤
      |(Q.load (slid (mirror hl hm u) y):ℝ)| *
        (Q.tiltAt n i (slid (mirror hl hm u) y) + |Q.rise n i (mirror hl hm u) y-c|) := by
  let v := mirror hl hm u
  let D := Q.tiltAt n i (slid v y) + |Q.rise n i v y-c|
  let A := univ.filter (fun z => P.site x.2 z = x.1+u)
  have hc : #A ≤ Q.load (slid v y) :=
    (h.fitted.count hu h.room).trans_le (Q.recover_count h.2.1.1 _)
  have hd : 0 ≤ D := add_nonneg (Q.incline_nn _ _) (abs_nonneg _)
  refine (sum_le_sum (s:=A) (g:=fun _ => D) ?_).trans ?_
  · intro z hz
    obtain ⟨w,hw,e⟩ := h.fitted.complete hu h.room z hz
    have he := Q.slot_incline (Q.answer n i) h.2.1.1 w
    rw [(mem_filter.mp hw).2] at he
    refine (abs_sub_le _ (Q.rise n i v y) _).trans (add_le_add ?_ le_rfl)
    rw [h.value e,rise,originShift,sub_sub_sub_cancel_right]
    exact he
  rw [sum_const,nsmul_eq_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hd

theorem size (hu : separation 0 u ≤ j) (i : Axis) :
    P.slotSum x (fun z => |P.bring Q hl hm j t x i y z - Q.rise n i (mirror hl hm u) y|) u ≤
      Q.sizeBill n i (mirror hl hm u) y := by
  simpa only [sub_self,abs_zero,add_zero,sizeBill] using
    h.deviation hu i (Q.rise n i (mirror hl hm u) y)

theorem height (hu : separation 0 u ≤ j) (i : Axis) :
    P.slotSum x (fun z => |P.bring Q hl hm j t x i y z|) u ≤
      Q.originBill n i (mirror hl hm u) y := by
  simpa only [sub_zero,mul_add,originBill,sizeBill] using h.deviation hu i 0

end companions

end Mott.Scene.Trial
