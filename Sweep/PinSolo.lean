module

public import Sweep.PinDual
public import Sweep.SprayMiss
public import Winding.Partners

/-! # One pin on a cycle reads its entire accumulated reward -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


open Spray

theorem next_mem_pins (hy : y ∈ mesh f P) : nextPin f (insert y P) y ∈ P := by
  have hp := next_mem f (mem_insert_self y P)
  by_cases h : y ∈ P
  · rw [insert_eq_of_mem h] at hp ⊢; exact hp
  rcases mem_insert.mp hp with he|ht
  · have hz := (next_arrival f (mem_insert_self y P)).2
    rw [he] at hz
    have hc := insert_hit (f := f) h
    rw [hz.sent_eq,flag_one (mem_singleton_self _),flag_zero (not_not.mpr hy)] at hc
    exact one_ne_zero hc |>.elim
  exact ht

theorem solo_arc {y : Toss α} (hs : solo f x y) (q : α → ℝ) :
    arc f (marks y) q x = ∑ z ∈ loop f x, q z := by
  have hm : x ∈ mesh f (marks y) := marked _ _ hs.1
  have ha (z) (hz : z ∈ mesh f (marks y)) :
      nextPin f (insert z (marks y)) z = x ↔ z ∈ loop f x := by
    have he := next_same f (insert z (marks y)) z
    refine ⟨fun hx => mem_loop.mpr (hx ▸ he.symm),fun hh => ?_⟩
    exact hs.2 _ (next_mem_pins hz) (he.symm.trans (mem_loop.mp hh).symm)
  have ht : loop f x ⊆ mesh f (marks y) := fun _ hz => covers hm (mem_loop.mp hz)
  rw [arc,← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext z
  rw [mem_filter]
  exact ⟨fun h => (ha z h.1).mp h.2,fun h => ⟨ht h,(ha z (ht h)).mpr h⟩⟩

theorem solo_bound (f : Perm α) (y : Toss α) (q : α → ℝ) :
    (∑ C ∈ loops f, (∑ z ∈ C, flag (solo f z y)) * cost q C) ≤
      ∑ z ∈ marks y, arc f (marks y) q z ^ 2 := by
  have hh (C : Finset α) (hC : C ∈ loops f) :
      (∑ z ∈ C, flag (solo f z y)) * cost q C =
      ∑ z, if loop f z = C ∧ solo f z y then arc f (marks y) q z ^ 2 else 0 := by
    rw [sum_mul,← sum_filter]
    have hi : univ.filter (fun z => loop f z = C ∧ solo f z y) = C.filter (fun z => solo f z y) := by
      ext z
      simp only [mem_filter,mem_univ,true_and]
      exact and_congr_left fun _ => ⟨fun h => h ▸ own _ _,identify hC⟩
    rw [hi,sum_filter]
    refine sum_congr rfl fun z hz => ?_
    by_cases he : solo f z y
    · rw [flag_one he,one_mul,ite_eq_left he,solo_arc he,identify hC hz,cost]
    rw [flag_zero he,zero_mul,ite_eq_right he]
  rw [sum_congr rfl hh,sum_comm,← univ_inter (marks y),← filter_mem_eq_inter,sum_filter]
  refine sum_le_sum fun z _ => ?_
  rw [sum_eq_single_of_mem (loop f z) (listed _ _)]
  · by_cases he : solo f z y
    · simp [he,he.1]
    simp [he]
    split <;> positivity
  intro C _ h
  exact ite_eq_right fun h' => h h'.1.symm

end Mott.Wind.Resolvent
