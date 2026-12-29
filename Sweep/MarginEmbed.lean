module

public import Sweep.BandResult

/-! # Compatibility of concentric observation windows with the canonical coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags Book Catalogue
variable {R J L M K n m d : ℕ} [NeZero L] [NeZero M] [NeZero K] {τ : Type}
  {hl : width R ≤ L} {hm : width R ≤ M} {hk : 2 ≤ K} {cal : Calendar τ m d}
  {f : Survey R K n m → ℝ} {u : Site L} {h h' r t : ℝ}


open scoped Fin.NatCast

theorem fin_nat (i : Fin L) : (i.val : Fin L) = i := by simp

theorem point_formula (hl : width R ≤ L) (u : Site L) (x : Disk R) (i : Axis) :
    pointAt hl u x i = u i - ((R+1:ℕ):Fin L) + ((x.val i).val : Fin L) := by
  change u i - (Patch.origin R i).castLE hl + (x.val i).castLE hl = _
  congr 2
  · exact (fin_nat _).symm
  exact (fin_nat _).symm

variable {hd : width R ≤ width J}

theorem middle_val (hd : width R ≤ width J) (x : Disk R) (i : Axis) :
    (pointAt hd (Patch.origin J) x i).val = J-R+(x.val i).val := by
  rw [point_formula]
  have hj : (Patch.origin J i) = ((J+1:ℕ):Fin (width J)) := (fin_nat _).symm
  have he : J+1 = J-R + (R+1) := by unfold width at hd; omega
  rw [hj,he,Nat.cast_add,add_sub_cancel_right,← Nat.cast_add,Fin.val_natCast]
  refine Nat.mod_eq_of_lt ?_
  have hh := (x.val i).isLt
  unfold width at *
  omega

theorem lift_point (hd : width R ≤ width J) (hj : width J ≤ L)
    (u : Site L) (x : Disk R) :
    locate (centred hj u) (pointAt hd (Patch.origin J) x) = pointAt (hd.trans hj) u x := by
  funext i
  rw [point_formula]
  change u i - (Patch.origin J i).castLE hj + (pointAt hd (Patch.origin J) x i).castLE hj = _
  have h₁ : (Patch.origin J i).castLE hj = ((J+1:ℕ):Fin L) := (fin_nat _).symm
  have h₂ : (pointAt hd (Patch.origin J) x i).castLE hj =
      ((pointAt hd (Patch.origin J) x i).val:Fin L) := (fin_nat _).symm
  have he : J+1 = J-R + (R+1) := by unfold width at hd; omega
  rw [h₁,h₂,middle_val,he]
  simp only [Nat.cast_add]
  abel

end Mott.Spatial
