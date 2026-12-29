module

public import Sweep.AtlasOffset

/-! # Distances in a disk well inside the common observation radius -/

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


theorem mirror_hop (hl : width R ≤ L) (hm : width R ≤ M)
    (hu : separation 0 u + 9*b ≤ R) (l : Trio b) :
    mirror hl hm (u+hop L l) = mirror hl hm u + hop M l := by
  have hb : b ≤ L := by unfold width at hl; omega
  have hh (v : Site L) (a : Site b) := (sep_triangle 0 v _).trans
    (Nat.add_le_add le_rfl (offset_length hb v a))
  have h₀ := hh u l.1
  have h₁ := hh (u+offset L l.1) l.2.1
  unfold hop
  simp only [← add_assoc]
  rw [mirror_offset hl hm (by omega),mirror_offset hl hm (by omega),mirror_offset hl hm (by omega)]

omit [NeZero L] in
theorem hood_short {a a' : Site L} (he : a' ∈ (cubicGraph L).hood a) :
    separation a a' ≤ 1 := by
  rcases cubic_mem.mp he with rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · simp
  · exact advance_dist _ _
  exact (sep_symm _ _).trans_le (advance_dist _ _)

theorem mirror_distance_le (hl : width R ≤ L) (hm : width R ≤ M)
    (hx : separation 0 x + j ≤ R) (hy : separation y x ≤ j) :
    separation (mirror hl hm y) (mirror hl hm x) ≤ j := by
  induction j generalizing y with
  | zero =>
    rw [sep_zero_iff.mp (Nat.eq_zero_of_le_zero hy),sep_self]
  | succ j ih =>
    by_cases h : y = x
    · simp [h]
    obtain ⟨e,he,hd,_⟩ := step_toward h
    have ho : dst e ∈ (cubicGraph L).hood y := by
      rw [← he]
      exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)
    have hh (z) (hz : separation z x ≤ j+1) :=
      mirror_mem hl hm (x:=z) ((sep_triangle _ x _).trans (by rw [sep_symm x z]; omega))
    exact (sep_triangle _ (mirror hl hm (dst e)) _).trans
      ((Nat.add_le_add (hood_short (street_hood (hh y hy) (hh _ (by omega)) ho))
        (ih (by omega) (by omega))).trans_eq (Nat.add_comm _ _))

theorem mirror_distance (hl : width R ≤ L) (hm : width R ≤ M)
    (hx : separation 0 x ≤ j) (hy : separation 0 y ≤ j) (hj : 3*j ≤ R) :
    separation (mirror hl hm y) (mirror hl hm x) = separation y x := by
  have he : separation y x ≤ j+j := (sep_triangle _ 0 _).trans
    (Nat.add_le_add ((sep_symm _ _).trans_le hy) hx)
  have hf := mirror_distance_le hl hm (x:=x) (y:=y) (j:=separation y x) (by omega) le_rfl
  refine le_antisymm hf ?_
  have h₁ := mirror_distance_le hm hl (x:=mirror hl hm x) (y:=mirror hl hm y)
    (j:=separation (mirror hl hm y) (mirror hl hm x))
    (by rw [mirror_length _ _ (by omega)]; omega) le_rfl
  rwa [mirror_back _ _ (by omega),mirror_back _ _ (by omega)] at h₁

end Mott.Spatial
