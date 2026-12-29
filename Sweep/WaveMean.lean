module

public import Sweep.WaveMove

/-! # The constant Fourier mode is unchanged by averaging -/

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


def constantMode (f : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :=
  (unif (Site L)).eval fun y => f (y,x.2)

omit [DecidableEq τ] in
theorem mode_uniform (f : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :
    (unif (Site L)).eval (fun u => f (slid u x)) = constantMode f x :=
  unif_equiv (Equiv.addLeft x.1) (fun y => f (y,x.2))

omit [DecidableEq τ] in
theorem mode_block (f : Root τ L K n m d → ℝ) :
    constantMode (block b f) = constantMode f := by
  funext x
  unfold constantMode block Spatial.smooth
  rw [Weighted.eval_swap]
  exact (Weighted.eval_congr _ (fun u _ => unif_equiv (Equiv.addRight (Spatial.offset L u))
    (fun y => f (y,x.2)))).trans (Weighted.const_eval _ (unif_total _) _)

omit [DecidableEq τ] in
theorem mode_broad (f : Root τ L K n m d → ℝ) :
    constantMode (broad b f) = constantMode f := by
  rw [broad,mode_block,mode_block,mode_block]

omit [DecidableEq τ] in
theorem block_one (f : Root τ L K n m d → ℝ) : block 1 f = f := by
  funext x
  unfold block Spatial.smooth
  have he (u : Site 1) : Spatial.offset L u = 0 := by
    funext i
    simp only [offset_cast,Fin.val_eq_zero,Nat.cast_zero,Pi.zero_apply]
  simp only [he,add_zero,Weighted.const_eval _ (unif_total _),Prod.mk.eta]

omit [DecidableEq τ] in
theorem broad_one (f : Root τ L K n m d → ℝ) : broad 1 f = f := by
  rw [broad,block_one,block_one,block_one]

end Mott.Scene
