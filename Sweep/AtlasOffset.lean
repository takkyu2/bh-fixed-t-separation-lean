module

public import Sweep.Atlas

/-! # Commuting a change of torus with each elementary averaging cube -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Patch Book Scene Scene.Trial
open scoped Fin.NatCast
variable {L M R b k j : ℕ} [NeZero L] [NeZero M] [NeZero b]
  {hl : width R ≤ L} {hm : width R ≤ M} {x y u v : Site L} {a w : Site M}


theorem mirror_point (hl : width R ≤ L) (hm : width R ≤ M) (z : Disk R) :
    mirror hl hm (pointAt hl 0 z) = pointAt hm 0 z := by
  refine mirror_eq (u:=0) (a:=0) ?_
  rw [zero_add,zero_add]
  exact ⟨z,rfl,rfl⟩

theorem mirror_short (hl : width R ≤ L) (hm : width R ≤ M)
    (h : j+3 ≤ R) (z : Disk j) :
    mirror hl hm (pointAt ((width_le (show j ≤ R by omega)).trans hl) 0 z) =
      pointAt ((width_le (show j ≤ R by omega)).trans hm) 0 z := by
  have he := mirror_point hl hm (innerDisk (b:=1) h 0 z)
  have hz (N : ℕ) [NeZero N] : offset N (0:Site 1) = 0 := by
    funext i
    simp [offset_cast]
  simpa only [inner_point,hz,zero_add] using he

theorem mirror_offset (hl : width R ≤ L) (hm : width R ≤ M)
    (hu : separation 0 u + 3*b ≤ R) (l : Site b) :
    mirror hl hm (u+offset L l) = mirror hl hm u + offset M l := by
  let j := separation 0 u
  have h₁ : j+3 ≤ R := by have := NeZero.pos b; unfold j; omega
  have h₂ : width j ≤ L := (width_le (show j ≤ R by omega)).trans hl
  obtain ⟨z,hz⟩ := point_onto h₂ (u:=0) (x:=u) (show separation 0 u ≤ j from le_rfl)
  have he := mirror_point hl hm (innerDisk hu l z)
  have aux (N : ℕ) [NeZero N] (hn : width R ≤ N) :
      pointAt hn 0 (innerDisk hu l z) =
      pointAt ((width_le (show j ≤ R by omega)).trans hn) 0 z + offset N l := by
    rw [inner_point,zero_add,← point_add,add_comm]
  rw [aux,aux] at he
  have hh := mirror_short hl hm h₁ z
  rw [hz] at hh
  rw [hz,← hh] at he
  exact he

end Mott.Spatial
