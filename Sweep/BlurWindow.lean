module

public import Sweep.BlurDirect

/-! # Geometric inclusion of a translated observation window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Patch Tags
open scoped Fin.NatCast
variable {R j b : ℕ}



theorem width_le (h : j ≤ R) : width j ≤ width R := by unfold width; omega

def innerDisk (h : j+3*b ≤ R) (u : Site b) (z : Disk j) : Disk R :=
  let hw := width_le (show j ≤ R by omega)
  let x := Patch.origin R + offset (width R) u
  ⟨pointAt hw x z,mem_ball.mpr ((sep_triangle _ x _).trans
    ((Nat.add_le_add (offset_length (by unfold width; omega) _ _) (point_bound hw x z)).trans
      (by omega)))⟩

theorem offset_cast {L : ℕ} [NeZero L] (u : Site b) (i : Axis) : offset L u i = ((u i).val:Fin L) := by
  apply Fin.ext
  rw [Fin.val_natCast]
  rfl

theorem inner_val (h : j+3*b ≤ R) (u : Site b) (z : Disk j) (i : Axis) :
    ((innerDisk h u z).val i).val = R-j+(u i).val+(z.val i).val := by
  dsimp only [innerDisk]
  rw [point_formula,Pi.add_apply,offset_cast]
  have he : (Patch.origin R i) = ((R+1:ℕ):Fin (width R)) := (fin_nat _).symm
  have hh : R+1 = R-j + (j+1) := by omega
  rw [he,hh,Nat.cast_add,add_right_comm,add_sub_cancel_right,← Nat.cast_add,
    ← Nat.cast_add,Fin.val_natCast]
  refine Nat.mod_eq_of_lt ?_
  have h₁ := (z.val i).isLt
  have h₂ := (u i).isLt
  unfold width at *
  omega

theorem inner_point {L : ℕ} [NeZero L] (h : j+3*b ≤ R) (hl : width R ≤ L) (x : Site L)
    (u : Site b) (z : Disk j) :
    pointAt hl x (innerDisk h u z) =
      pointAt ((width_le (show j ≤ R by omega)).trans hl) (x+offset L u) z := by
  funext i
  rw [point_formula,point_formula,inner_val,Pi.add_apply,offset_cast]
  have he : R+1 = R-j + (j+1) := by omega
  rw [he]
  simp only [Nat.cast_add]
  abel

end Mott.Spatial
