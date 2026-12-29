module

public import Sweep.ReadSeat

/-! # An intrinsic local port description, with no choice of label frame in the data -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}


open Spatial

theorem port_at {k : ℕ} (hk : k < input (atTime B.z t) x) :
    ∃ a : Port p n m, a.1 = t ∧ B.chart.site a = x ∧ B.rank a = k := by
  rw [atTime,B.chart.source] at hk
  let z : Slots (B.chart.profile t) := ⟨x,⟨k,hk⟩⟩
  refine ⟨(t,(frame (B.chart.profile t)).symm z),rfl,?_⟩
  have he := (frame (B.chart.profile t)).apply_symm_apply z
  exact ⟨congrArg Sigma.fst he,congrArg (fun v => v.2.val) he⟩

theorem seated_iff {k : ℕ} : Seated B.bag t x k y ↔
    ∃ a : Port p n m, a.1 = t ∧ B.chart.site a = x ∧ B.rank a = k ∧ B.chart.dest a = y := by
  rw [bag,seated_pieces B.routed]
  constructor
  · rintro ⟨hk,h⟩
    obtain ⟨a,rfl,rfl,rfl⟩ := B.port_at (x := x) (t := t) hk
    obtain ⟨_,ha⟩ := B.located (s := a) rfl
    exact ⟨a,rfl,rfl,rfl,ha.trans h⟩
  rintro ⟨a,rfl,rfl,rfl,rfl⟩
  obtain ⟨hk,ha⟩ := B.located (s := a) rfl
  exact ⟨hk,ha.symm⟩

theorem seated (s : Port p n m) : Seated B.bag s.1 (B.chart.site s) (B.rank s) (B.chart.dest s) :=
  B.seated_iff.mpr ⟨s,rfl,rfl,rfl,rfl⟩

end Mott.Book
