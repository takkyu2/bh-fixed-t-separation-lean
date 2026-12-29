module

public import Sweep.PinSignal

/-! # The extra-loop contribution is a full loop sum in either direction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


theorem painted (hy : y ∉ mesh f P) (z : α) :
    sent f (insert y P) {y} z = flag (z ∈ loop f y) := by
  refine congrArg flag (propext ?_)
  constructor
  · rintro ⟨p,hp,h⟩
    rw [mem_loop,← mem_singleton.mp hp]; exact h.same
  intro hz
  have hm : z ∈ mesh f (insert y P) := by rw [add_one]; exact mem_union_right _ hz
  obtain ⟨p,hp⟩ := (mem_mesh.mp hm).arc
  rcases mem_insert.mp hp.mem with rfl|h
  · exact ⟨_,mem_singleton_self _,hp⟩
  exact (disjoint_left.mp (apart hy) (mem_mesh.mpr ⟨_,h,hp.same⟩) hz).elim

theorem one_out (h : One f B P) (q : α → ℝ) (z : α) :
    out f B P q z = (∑ x ∈ B \ mesh f P, q x) * flag (z ∈ B \ mesh f P) := by
  let C := B \ mesh f P
  have hs : B.filter (· ∈ C) = C := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr (show C ⊆ B from sdiff_subset)]
  have ha (y : α) : coeff f B P y z = if y ∈ C then flag (z ∈ C) else 0 := by
    by_cases hy : y ∈ C
    · have he := (one_insert h).mpr hy
      rw [coeff,flag_one he,one_mul,ite_eq_left hy,painted (Finset.mem_sdiff.mp hy).2,← gap he h.1]
    rw [coeff,flag_zero (mt (one_insert h).mp hy),zero_mul,ite_eq_right hy]
  simp only [out,ha,mul_ite,mul_zero,← sum_filter,hs,← sum_mul,C]

theorem none_out (hn : mesh f P ≠ B) (h : ¬One f B P) (q : α → ℝ) (z : α) :
    out f B P q z = 0 := by
  refine sum_eq_zero fun y _ => ?_
  have he : mesh f (insert y P) ≠ B := fun hy => h ⟨hn,y,hy⟩
  rw [coeff,flag_zero he,zero_mul,mul_zero]

def lost (f : Perm α) (B P : Finset α) (q : α → ℝ) :=
  if One f B P then ∑ x ∈ B \ mesh f P, q x else 0

theorem off_sum (hn : mesh f P ≠ B) (q : α → ℝ) :
    ∑ z ∈ B, q z * out f B P q z = lost f B P q ^ 2 := by
  by_cases h : One f B P
  · have hs : B.filter (· ∈ B \ mesh f P) = B \ mesh f P := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr sdiff_subset]
    simp only [one_out h,flag,mul_ite,mul_one,mul_zero,← sum_filter,hs,← sum_mul,lost,
      ite_eq_left h,sq]
  simp [none_out hn h,lost,h]

end Mott.Wind.Resolvent
