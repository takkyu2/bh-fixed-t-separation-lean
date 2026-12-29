module

public import Sweep.CutFilm

/-! # The physical displacement is lifted before and after contraction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} {r w h ε : ℝ}
variable [NeZero K] (B : Book τ L K n m p d)

variable [NeZero p] [Fintype τ] [DecidableEq τ] {π : Reel p n m}

theorem active_contacts (π : Reel p n m) :
    Active (B.contacts.circuit π) (activeFilm B) := fun a =>
  ⟨mem_union_left _ (mem_union_right _ (left_moves B a)),mem_union_right _
    (mem_image_of_mem B.right (mem_univ a))⟩

omit [DecidableEq τ] in
theorem off_disp (i : Axis) (z : Port p n m) (hz : z ∉ activeFilm B) : disp B i z = 0 := by
  simp only [disp,filmD_site,off_movie B hz,seam_diag,mul_zero,zero_add,sub_self]

theorem off_coordinate (h : B.chart.Follows π) (i : Axis) (c : Toss B.Mark)
    (z : Port p n m) (hz : z ∉ activeFilm B) :
    coordinate B i ((B.contacts.circuit π).run c z) = coordinate B i z := by
  rw [coordinate,coordinate,Contacts.circuit_run,B.contacts.change_follows c h,
    off_movie B hz]

omit [Fintype τ] in
theorem disp_lifted (h : B.chart.Follows π) (i : Axis) :
    Lifted (B.contacts.circuit π) (disp B i) (coordinate B i) L := by
  intro c z
  refine ⟨disp_bound B i z,?_⟩
  have ha : ∃ k : ℤ, seam i (B.chart.site z) (B.chart.dest z) = (k:ℝ) := by
    unfold seam
    split
    · exact ⟨1,by simp⟩
    split
    · exact ⟨-1,by simp⟩
    exact ⟨0,by simp⟩
  obtain ⟨k,hk⟩ := ha
  refine ⟨k,?_⟩
  rw [disp,filmD_site,hk,coordinate,coordinate,Contacts.circuit_run,B.contacts.change_follows c h]
  ring

theorem active_lift (h : B.chart.Follows π) (i : Axis) :
    Lifted (compressed (B.contacts.circuit π) (B.contacts.built _) (active_contacts B π))
      (datum (activeFilm B) (disp B i)) (datum (activeFilm B) (coordinate B i)) L :=
  compressed_lift _ (B.contacts.built _) (active_contacts B π)
    (disp_lifted B h i) (off_coordinate B h i)

end Mott.Wind.Resolvent
