module

public import Sweep.ReadFrame

/-! # Oriented displacement is unchanged by the centred embedding, even across a seam -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}

open Wind Wind.Resolvent
variable [NeZero L] [NeZero M] {a b : Disk R}
  {hm : width R ≤ M} {u' : Site M} {x' y' : Site M}


theorem disk_core (a : Disk R) : a.val ∈ core (width R) := by
  have hh : Interior (Patch.origin R) (R+1) := by
    intro j
    simp only [Patch.origin,width]
    omega
  exact mem_filter.mpr ⟨mem_univ _,hh.shift (Nat.add_le_add_right (mem_ball.mp a.property) 1)⟩

theorem disk_hood (hl : width R ≤ L) (u : Site L) (a b : Disk R) :
    pointAt hl u b ∈ (cubicGraph L).hood (pointAt hl u a) ↔
      b.val ∈ (cubicGraph (width R)).hood a.val :=
  (same_cube (centred hl u) 1).zone a (disk_core a) b (disk_core b)

omit [NeZero L] in
theorem jump_edge (hL : 3 ≤ L) (i : Axis) (e : Edge L) :
    jumpR i (src e) (dst e) = (Mott.step e i:ℝ) := by
  have hh : ((dst e i).val:ℝ) - (src e i).val + L * (across e i:ℝ) = (Mott.step e i:ℝ) := by
    exact_mod_cast edge_lift e i
  rw [jumpR,seam_edge hL]
  linarith only [hh]

theorem disk_jump (hl : width R ≤ L) (u : Site L) (i : Axis) (a b : Disk R)
    (he : b.val ∈ (cubicGraph (width R)).hood a.val) :
    jumpR i (pointAt hl u a) (pointAt hl u b) = jumpR i a.val b.val := by
  let F := centred hl u
  have hp := F.lower
  have hL := hp.trans hl
  change jumpR i (F.loc a) (F.loc b) = _
  rcases cubic_mem.mp he with he|⟨j,hj⟩|⟨j,hj⟩
  · rw [he]
    simp [jumpR]
  · rw [← hj,F.ahead_loc (((mem_filter.mp (disk_core a)).2 j).2)]
    exact (jump_edge hL i (F.loc a,j,true)).trans (jump_edge hp i (a.val,j,true)).symm
  rw [← hj,F.ahead_loc (((mem_filter.mp (disk_core b)).2 j).2)]
  exact (jump_edge hL i (F.loc b,j,false)).trans (jump_edge hp i (b.val,j,false)).symm

end Mott.Spatial
