module

public import Sweep.WavePair

/-! # One dyadic increment as an average of translates of the old field -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


variable {b : ℕ} [NeZero b]


open Trial
variable {u v : Site L} {l j : ℕ} {f g : Root τ L K n m d → ℝ}
open scoped Fin.NatCast


def stair (b : ℕ) [NeZero b] (f : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :=
  (unif (Site 2)).eval fun u => f (slid (corner b L u) x)

omit [DecidableEq τ] in
theorem double_eq (f : Root τ L K n m d → ℝ) :
    block (2*b) f = stair b (block b f) := funext (double_block _)

omit [DecidableEq τ] in
theorem stair_comm (f : Root τ L K n m d → ℝ) :
    block b (stair b f) = stair b (block b f) := by
  funext x
  unfold block Spatial.smooth stair
  rw [Weighted.eval_swap]
  exact Weighted.eval_congr _ fun u _ => slide_blocks b (corner b L u) f x

omit [DecidableEq τ] in
theorem broad_stairs (f : Root τ L K n m d → ℝ) :
    broad (2*b) f = stair b (stair b (stair b (broad b f))) := by
  simp only [broad,double_eq,stair_comm]

abbrev Corners := Site 2 × Site 2 × Site 2
def increment (b L : ℕ) [NeZero b] [NeZero L] (c : Corners) :=
  corner b L c.1 + (corner b L c.2.1 + corner b L c.2.2)

omit [DecidableEq τ] in
theorem broad_double (f : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :
    broad (2*b) f x = (unif Corners).eval
      (fun c => broad b f (slid (increment b L c) x)) := by
  rw [broad_stairs]
  simp only [Corners,unif_prod,stair,slid,increment,add_assoc]

theorem distance_plus (u v x : Site L) :
    separation (x+u) (x+v) = separation u v := by
  rw [← off_distance,add_sub_add_left_eq_sub,off_distance]

theorem extend_distance (x y : Site L) :
    separation 0 (x+y) ≤ separation 0 x + separation 0 y := by
  refine (sep_triangle _ x _).trans ?_
  simpa only [add_zero] using (Nat.add_le_add_left (distance_plus 0 y x).le (separation 0 x))

theorem increment_length (hb : 2*b ≤ L) (c : Corners) :
    separation 0 (increment b L c) ≤ 18*b := by
  apply (extend_distance _ _).trans
  exact (Nat.add_le_add (corner_length hb _) ((extend_distance _ _).trans
    (Nat.add_le_add (corner_length hb _) (corner_length hb _)))).trans (by omega)

end Mott.Scene
