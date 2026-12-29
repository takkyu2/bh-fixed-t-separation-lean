module

public import Sweep.TagMap

/-! # The centered embedding is isometric from the origin and covers every smaller ball -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch
variable {R L k n m d K : ℕ} [NeZero L] {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site (width R)) k}

theorem centre_iso (hl : width R ≤ L) (x : Site L) (u : Site (width R)) :
    separation x (locate (centred hl x) u) = separation (Patch.origin R) u := by
  let F := centred hl x
  have he : F.loc (Patch.origin R) = x := centred_origin hl x
  change separation x (F.loc u) = _
  conv_lhs => lhs; rw [← he]
  apply sum_congr rfl
  intro i _
  change ringSep (F.loc (Patch.origin R) i) (F.loc u i) = ringSep (Patch.origin R i) (u i)
  rw [F.axis_sep]
  have hu : (u i).val < 2*R+3 := (u i).isLt
  have hl' : 2*R+3 ≤ L := hl
  change min (Nat.dist (R+1) (u i).val) (L - Nat.dist (R+1) (u i).val) =
    min (Nat.dist (R+1) (u i).val) (2*R+3 - Nat.dist (R+1) (u i).val)
  unfold Nat.dist
  omega

theorem ball_core (hd : d ≤ R) (ha : inside (Patch.origin R) d a) (i : Fin k) :
    a i ∈ core (width R) := by
  have hh : Interior (Patch.origin R) (R+1) := by
    intro j
    simp only [Patch.origin,width]
    omega
  exact mem_filter.mpr ⟨mem_univ _,hh.shift (Nat.add_le_add_right ((ha i).trans hd) 1)⟩

theorem inside_map (hl : width R ≤ L) (x : Site L) (a : Config (Site (width R)) k) :
    inside x d (liftTags (locate (centred hl x)) k a) ↔ inside (Patch.origin R) d a := by
  simp only [inside,lift_at,centre_iso]

theorem inside_image (hl : width R ≤ L) (hd : d ≤ R) {p : Config (Site L) k}
    (ha : inside x d p) : p ∈ Set.range (liftTags (locate (centred hl x)) k) := by
  have he (i : Fin k) : ∃ y, locate (centred hl x) y = p i := by
    have hu := centred_cover hl ((ha i).trans hd)
    rw [← locate_window] at hu
    obtain ⟨y,_,hy⟩ := mem_map.mp hu
    exact ⟨y,hy⟩
  choose q hq using he
  exact ⟨q,funext hq⟩

end Mott.Tags

