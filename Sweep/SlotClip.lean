module

public import Sweep.WindowFactor

/-! # Reading one physical cycle after excising all inactive slots -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}

open Spray
variable {p : ℕ} {r ξ : ℝ}


def clip (T C : Finset α) := univ.filter (fun x : T => x.val ∈ C)

omit [Fintype α] in
theorem clip_mem {v : T} : v ∈ clip T C ↔ v.val ∈ C := by simp [clip]

theorem clip_loop (f : Perm α) (v : T) :
    clip T (loop f v.val) = loop (reduced f T) v := by
  ext z
  rw [clip_mem,mem_loop,mem_loop,reduced_same]

theorem clip_identify (hc : C ∈ loops f) (hx : x ∈ C) (ht : x ∈ T) :
    clip T C = loop (reduced f T) ⟨x,ht⟩ := by
  rw [← identify hc hx]
  exact clip_loop f ⟨x,ht⟩

theorem clip_mem_loops (ht : transversal f T) (hc : C ∈ loops f) :
    clip T C ∈ loops (reduced f T) := by
  obtain ⟨x,hx⟩ := ht C hc
  rw [clip_identify hc (mem_inter.mp hx).1 (mem_inter.mp hx).2]
  exact listed _ _

theorem clip_inj (ht : transversal f T) :
    Set.InjOn (clip T) (loops f : Set (Finset α)) := by
  intro A ha B hb he
  obtain ⟨x,hx⟩ := ht A ha
  obtain ⟨ha',ht'⟩ := mem_inter.mp hx
  have hv : (⟨x,ht'⟩ : T) ∈ clip T A := clip_mem.mpr ha'
  rw [he] at hv
  exact (identify ha ha').symm.trans (identify hb (clip_mem.mp hv))

theorem clip_sum (ht : transversal f T) (F : Finset T → ℝ) :
    ∑ C ∈ loops f, F (clip T C) = ∑ A ∈ loops (reduced f T), F A := by
  rw [← sum_image (clip_inj ht)]
  congr 1
  ext A
  refine ⟨fun ha => ?_,fun ha => ?_⟩
  · obtain ⟨C,hc,rfl⟩ := mem_image.mp ha
    exact clip_mem_loops ht hc
  obtain ⟨x,rfl⟩ := representative ha
  exact mem_image.mpr ⟨loop f x.val,listed _ _,clip_loop f x⟩

theorem clip_cost (h : ∀ z ∉ T, q z = 0) (C : Finset α) :
    cost (datum T q) (clip T C) = cost q C := by
  rw [cost,cost,clip,sum_filter]
  change (∑ z : T, if z.val ∈ C then q z.val else 0)^2 = _
  rw [cut_sum (q := fun z => if z ∈ C then q z else 0) (fun z hz => by simp [h z hz]),
    ← sum_filter,filter_mem_eq_inter,univ_inter]

end Mott.Wind.Resolvent
