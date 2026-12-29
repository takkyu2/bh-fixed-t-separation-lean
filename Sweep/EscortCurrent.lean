module

public import Sweep.EscortMap

/-! # Matching the current and the diagonal charge in the canonical sample -/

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


theorem line_at (P : Trial cal s r w a L K) (hx : P.regular x.2) (u : Site L) (i : Axis) :
    P.current i (slid u x) = collectAt (P.site x.2) (P.drive x.2 i) (x.1+u) := by
  rw [current,ite_eq_left (show P.regular (slid u x).2 from hx)]
  rfl

theorem rebate_at (P : Trial cal s r w a L K) (hx : P.regular x.2) (u : Site L) (i : Axis) :
    P.rebate n i u x = collectAt (P.site x.2)
      (fun z => P.drive x.2 i z * P.drive x.2 i z) (x.1+u) / 2 := by
  have he : P.sourceAt n i x.2 = P.drive x.2 i := by rw [sourceAt,ite_eq_left hx]
  rw [rebate,density,ite_eq_left (show P.regular (slid u x).2 from hx)]
  simp only [slid,he,collectAt]
  rfl

namespace companions
variable (h : P.companions Q hl hm j t x y)
include h

theorem line (hu : separation 0 u ≤ j) (i : Axis) :
    P.current i (slid u x) = Q.current i (slid (mirror hl hm u) y) := by
  rw [P.line_at h.1.1,Q.line_at h.2.1.1]
  exact h.fitted.sum hu h.room fun _ _ e => h.drive_eq e i

theorem rebate (hu : separation 0 u ≤ j) (i : Axis) :
    P.rebate n i u x = Q.rebate n i (mirror hl hm u) y := by
  rw [P.rebate_at h.1.1,Q.rebate_at h.2.1.1]
  exact congrArg (· / 2) (h.fitted.sum hu h.room fun _ _ e => by rw [h.drive_eq e i])

theorem wide [NeZero b] (hu : separation 0 u + 9*b ≤ j) (i : Axis) :
    broad b (P.current i) (slid u x) =
      broad b (Q.current i) (slid (mirror hl hm u) y) := by
  have hR := h.room
  have hb : b ≤ L := by unfold width at hl; omega
  rw [broad_hop,broad_hop]
  refine eval_congr _ fun z _ => ?_
  have hh := (extend_distance u _).trans ((Nat.add_le_add le_rfl (hop_span hb z)).trans hu)
  have he := h.line hh i
  rw [mirror_hop hl hm (hu.trans hR)] at he
  simpa only [slid,add_assoc] using he

end companions

end Mott.Scene.Trial
