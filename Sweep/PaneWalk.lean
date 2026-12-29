module

public import Sweep.PaneFace

/-! # Averaging over a translated test region inside one observation window -/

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


theorem move_price (hb : b ≤ L) (hc : 0 ≤ c)
    (h : ∀ x, separation u x ≤ j+(3*b+1) → |f x| ≤ c) (hj : separation u v ≤ j) :
    |smooth b f v - smooth b f u| * b ≤ j*(2*c) := by
  let Q := unif Unit
  let F := fun x (_ : Unit) => smooth b f x * b
  have he (x y : Site L) : Q.variation F x y = |smooth b f x - smooth b f y| * b := by
    rw [Weighted.variation]
    simp only [F,← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    exact Q.const_eval (unif_total _) _
  rw [← he]
  refine Q.walk_ahead (by positivity) ?_ ((sep_symm v u).trans_le hj)
  intro x i hx
  rw [he]
  exact face_price hb i fun y hy => h y ((sep_triangle _ x _).trans (Nat.add_le_add hx hy))

theorem smooth_abs (hb : b ≤ L) (h : ∀ x, separation u x ≤ 3*b → |f x| ≤ c) :
    |smooth b f u| ≤ c :=
  (unif (Site b)).abs_upper (unif_total _) fun y _ => h _ (offset_length hb u y)

theorem smooth_cost (hb : b ≤ L) (h : ∀ x, separation u x ≤ 3*b → f x ≤ c) :
    smooth b f u ≤ c :=
  (unif (Site b)).eval_upper (unif_total _) fun y _ => h _ (offset_length hb u y)

omit [NeZero b] in
theorem smooth_move (b : ℕ) (f : Site L → ℝ) (u v : Site L) :
    smooth b (fun x => f (x+v)) u = smooth b f (u+v) :=
  Weighted.eval_congr _ fun _ _ => by rw [add_right_comm]

omit [NeZero b] in
theorem smooth_of_eval {Ω : Type} (Q : Weighted Ω) (f : Ω → Site L → ℝ) (b : ℕ) (u : Site L) :
    smooth b (fun x => Q.eval (fun z => f z x)) u = Q.eval (fun z => smooth b (f z) u) :=
  Weighted.eval_swap _ _ _

end Mott.Spatial
