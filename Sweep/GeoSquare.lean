module

public import Sweep.GeoRoute
public import Sweep.GeoTorus

/-! # Triangles and equal-length detours in the cubic chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


theorem no_triangle : ∀ i j k : Dir, vec i + vec j ≠ vec k := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem two_orders : ∀ i j k l : Dir, vec i + vec j ≠ 0 →
    vec i + vec j = vec k + vec l → i = k ∨ j = k := by decide +kernel

variable {S : Type} [AddCommGroup S] {A : S → Finset S} (F : Frame A)

include F

theorem Frame.reverse {x y : S} (h : y ∈ A x) : x ∈ A y := by
  obtain ⟨i,rfl⟩ := (F.image _ _).mp h
  exact (F.image _ _).mpr ⟨invDir i,by rw [vec_neg,map_neg,add_neg_cancel_right]⟩

theorem Frame.three {x y u : S} (h : y ∈ A x) (hx : x ∈ A u) (hy : y ∈ A u) : False := by
  obtain ⟨i,hi⟩ := (F.image _ _).mp hx
  obtain ⟨j,hj⟩ := (F.image _ _).mp h
  obtain ⟨k,hk⟩ := (F.image _ _).mp hy
  rw [hi,add_assoc,← map_add,hk,add_right_inj] at hj
  exact no_triangle i j k (F.faithful (((small_vec _).add (small_vec _)).mono (by decide))
    ((small_vec _).mono (by decide)) hj.symm)

theorem Frame.detour {x y z u : S} (hne : x ≠ z)
    (hx : x ∈ A y) (hz : z ∈ A y) (hu : x ∈ A u) (hzu : z ∈ A u) (h : u ≠ y) :
    u = x + (z-y) := by
  obtain ⟨i,hi⟩ := (F.image _ _).mp (F.reverse hx)
  obtain ⟨j,hj⟩ := (F.image _ _).mp hz
  obtain ⟨k,hk⟩ := (F.image _ _).mp (F.reverse hu)
  obtain ⟨l,hl⟩ := (F.image _ _).mp hzu
  have e : z = x + F.emb (vec i + vec j) := by rw [hj,hi,add_assoc,map_add]
  have he : vec i + vec j ≠ 0 := by
    intro he
    rw [he,map_zero,add_zero] at e
    exact hne e.symm
  rw [hk,add_assoc,← map_add,e,add_right_inj] at hl
  have hh := F.faithful (((small_vec _).add (small_vec _)).mono (by decide))
    (((small_vec _).add (small_vec _)).mono (by decide)) hl
  rcases two_orders i j k l he hh with ht|ht
  · exact False.elim (h (by rw [hk,hi,ht]))
  rw [hk,hj,ht,add_sub_cancel_left]

theorem Frame.network [DecidableEq S] : Network A :=
  ⟨F.simple,fun h => F.reverse h,fun x => (F.degree x).le,
    fun h hx hy => F.three h hx hy,fun h hx hz hu hu' hv hv' hu₀ hv₀ =>
      (F.detour h hx hz hu hu' hu₀).trans (F.detour h hx hz hv hv' hv₀).symm⟩

end Sweep.Geo
