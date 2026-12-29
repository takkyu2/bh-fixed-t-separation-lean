module

public import Sweep.SoftSplit

/-! # Deterministic reconstruction of loop currents from arrival-labeled arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


theorem sum_arrival (f : Perm α) (P : Finset α) (q : α → ℝ) (g : α → ℝ) :
    ∑ z ∈ P, arc f P q z * g z =
      ∑ y ∈ mesh f P, q y * g (nextPin f (insert y P) y) := by
  simp only [arc,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_eq_single_of_mem _ (next_mem_pins hy),ite_eq_left rfl]
  exact fun z _ hz => by rw [ite_eq_right (Ne.symm hz),zero_mul]

theorem sum_arcs (f : Perm α) (P : Finset α) (q : α → ℝ) :
    ∑ z ∈ P, arc f P q z = flow q (mesh f P) := by
  simpa only [mul_one,flow] using sum_arrival f P q (fun _ => 1)

theorem sum_arcs_inside (hc : C ∈ loops f) (P : Finset α) (q : α → ℝ) :
    ∑ z ∈ P, arc f P q z * flag (z ∈ C) = flow q (mesh f P ∩ C) := by
  rw [sum_arrival,flow,← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  have hh : nextPin f (insert z P) z ∈ C ↔ z ∈ C := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hc
    rw [mem_loop,mem_loop]
    have hn := next_same f (insert z P) z
    exact ⟨fun h => h.trans hn.symm,fun h => h.trans hn⟩
  simp [flag,hh]

theorem sum_matched (f : Perm α) (P : Finset α) (q : α → ℝ) :
    ∑ x ∈ P, ∑ y ∈ P, arc f P q x * (arc f P q y * flag (y ∈ loop f x)) =
      ∑ C ∈ loops f, (flow q (mesh f P ∩ C)) ^ 2 := by
  have h (x : α) (_ : x ∈ P) := listed f x
  simp only [← mul_sum,sum_arcs_inside (listed f _)]
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun C hc => ?_
  rw [sum_filter]
  conv_rhs => rw [sq,← sum_arcs_inside hc P q,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ C
  · rw [ite_eq_left (identify hc hx),flag_one hx,mul_one,sum_arcs_inside hc,identify hc hx]
  have hn : loop f x ≠ C := fun he => hx (he ▸ own f x)
  rw [ite_eq_right hn,flag_zero hx,mul_zero,zero_mul]

theorem all_packets (f : Perm α) (P : Finset α) (q : α → ℝ) :
    self q f =
      (∑ x ∈ P, ∑ y ∈ P, arc f P q x * (arc f P q y * flag (y ∈ loop f x))) +
      removedPower f P q := by
  rw [sum_matched,removedPower,dark,sum_filter,← sum_add_distrib,self]
  refine sum_congr rfl fun C hc => ?_
  by_cases h : Disjoint C P
  · have hd := dark_off (mem_filter.mpr ⟨hc,h⟩ : C ∈ dark f P)
    rw [ite_eq_left h,disjoint_iff_inter_eq_empty.mp hd]; simp [flow]
  have ht : C ⊆ mesh f P := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hc
    have hx := mem_mesh.mpr (not_not.mp (mt (no_pin _ _ _).mpr h))
    exact fun _ hy => covers hx (mem_loop.mp hy)
  rw [ite_eq_right h,add_zero,inter_eq_right.mpr ht]
  rfl

end Mott.Wind.Resolvent
