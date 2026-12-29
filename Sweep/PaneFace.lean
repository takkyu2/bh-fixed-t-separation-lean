module

public import Sweep.PaneShift

/-! # Local translation estimate for the normalized spatial average -/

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


omit [NeZero L] in
theorem advance_dist (u : Site L) (i : Axis) : separation u (ahead u i) ≤ 1 := by
  simpa using (ahead_sep u u i).2

theorem add_advance (x y : Site L) (i : Axis) :
    ahead x i + y = x + ahead y i := by
  rw [add_comm,← advance_add,add_comm y,advance_add]

theorem face_price (hb : b ≤ L) (i : Axis)
    (h : ∀ x, separation u x ≤ 3*b+1 → |f x| ≤ c) :
    |smooth b f (ahead u i) - smooth b f u| * b ≤ 2*c := by
  let Q := unif (Site b)
  have hh : smooth b f u = Q.eval fun x => f (u + offset L (ahead x i)) := by
    have he (x : Site b) : ahead x i = x + ahead 0 i := by rw [← advance_add,add_zero]
    refine (unif_equiv (Equiv.addRight (ahead 0 i)) (fun x : Site b => f (u+offset L x))).symm.trans ?_
    refine Q.eval_congr fun x _ => ?_
    rw [he x]
    rfl
  rw [hh,smooth,← Weighted.eval_sub]
  have hn := face_mean i (rim b)
  refine le_trans ?_ ((congrArg (2*c * ·) hn).trans (mul_one _)).le
  rw [← mul_assoc,← Weighted.eval_mul]
  refine mul_le_mul_of_nonneg_right ((Q.abs_eval _).trans (Q.eval_mono fun x _ => ?_))
    (by positivity)
  by_cases hx : x i = rim b
  · rw [flag_one hx,mul_one,two_mul]
    refine (abs_sub _ _).trans (add_le_add (h _ ?_) (h _ ?_))
    · rw [add_advance,← advance_add]
      exact (sep_triangle _ (u+offset L x) _).trans
        (Nat.add_le_add (offset_length hb u x) (advance_dist _ _))
    exact Nat.le_succ_of_le (offset_length hb u _)
  rw [flag_zero hx,mul_zero,advance_offset i x hx,add_advance,sub_self,abs_zero]

end Mott.Spatial
