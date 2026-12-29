module

public import Sweep.ReadJump

/-! # The centred disk imposes a common site relation in two periodic boxes -/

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


def street (hl : width R ≤ L) (hm : width R ≤ M) (u : Site L) (u' : Site M)
    (x : Site L) (x' : Site M) := ∃ a, pointAt hl u a = x ∧ pointAt hm u' a = x'

omit [NeZero L] [NeZero M] in
theorem street_pair : Pairing (street hl hm u u') := by
  rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
  rw [(point_inj hl u).eq_iff,(point_inj hm u').eq_iff]

omit [NeZero M] in
theorem street_at (hl : width R ≤ L) (hm : width R ≤ M) (u' : Site M)
    (hx : separation u x ≤ R) : ∃ x', street hl hm u u' x x' := by
  obtain ⟨a,rfl⟩ := point_onto hl hx
  exact ⟨_,a,rfl,rfl⟩

theorem street_dist (h : street hl hm u u' x x') : separation u x = separation u' x' := by
  obtain ⟨a,rfl,rfl⟩ := h
  rw [point_distance,point_distance]

theorem street_hood (h : street hl hm u u' x x') (h' : street hl hm u u' y y')
    (hy : y ∈ (cubicGraph L).hood x) : y' ∈ (cubicGraph M).hood x' := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact (disk_hood hm u' _ _).mpr ((disk_hood hl u _ _).mp hy)

theorem street_jump (h : street hl hm u u' x x') (h' : street hl hm u u' y y')
    (hy : y ∈ (cubicGraph L).hood x) (i : Axis) : jumpR i x y = jumpR i x' y' := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  have ht := (disk_hood hl u _ _).mp hy
  exact (disk_jump hl u i a b ht).trans (disk_jump hm u' i a b ht).symm

omit [NeZero L] [NeZero M] in
theorem street_flip : Flip (street hl hm u u') = street hm hl u' u := by
  funext x' x
  exact propext (exists_congr fun _ => and_comm)

end Mott.Spatial
