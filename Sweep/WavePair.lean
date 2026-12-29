module

public import Sweep.WickTail

/-! # Splitting the fine and coarse coordinates of a doubled cube -/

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


def twoCube (b : ℕ) : Site 2 × Site b ≃ Site (2*b) where
  toFun x i := finProdFinEquiv (x.1 i,x.2 i)
  invFun y := (fun i => (finProdFinEquiv.symm (y i)).1,fun i => (finProdFinEquiv.symm (y i)).2)
  left_inv x := by ext <;> simp
  right_inv y := by funext i; exact finProdFinEquiv.apply_symm_apply _

def corner (b L : ℕ) [NeZero b] [NeZero L] (u : Site 2) :=
  Spatial.offset L (twoCube b (u,0))

theorem corner_length (hb : 2*b ≤ L) (u : Site 2) :
    separation (0:Site L) (corner b L u) ≤ 6*b := by
  have hh := offset_length hb (0:Site L) (twoCube b (u,0))
  rw [zero_add,← mul_assoc] at hh
  exact hh

theorem corner_add (L : ℕ) [NeZero L] (u : Site 2) (v : Site b) :
    Spatial.offset L (twoCube b (u,v)) = corner b L u + Spatial.offset L v := by
  funext i
  simp only [corner,Pi.add_apply,offset_cast,twoCube,Equiv.coe_fn_mk,finProdFinEquiv_apply_val,
    Pi.zero_apply,Fin.val_zero,zero_add,Nat.cast_add]
  exact add_comm _ _

omit [DecidableEq τ] in
theorem double_block (f : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :
    block (2*b) f x = (unif (Site 2)).eval (fun u => block b f (slid (corner b L u) x)) := by
  unfold block Spatial.smooth
  rw [← unif_equiv (twoCube b),unif_prod]
  simp only [corner_add,slid,add_assoc]

omit [DecidableEq τ] [NeZero b] in
theorem slide_blocks (b : ℕ) (u : Site L) (f : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :
    block b (fun y => f (slid u y)) x = block b f (slid u x) := by
  unfold block Spatial.smooth
  refine Weighted.eval_congr _ fun z _ => ?_
  simp only [slid,add_right_comm x.1 (Spatial.offset L z) u]

end Mott.Scene
