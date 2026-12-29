module

public import Sweep.CutCircuit

/-! # Exact cycle relation on the compressed state space -/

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


variable {T : Finset α}

theorem reduced_same (f : Perm α) (x y : T) :
    (reduced f T).SameCycle x y ↔ f.SameCycle x y := by
  constructor
  · intro h
    exact follow (A := fun z : T => f.SameCycle x z) .rfl h fun z hz =>
      hz.trans (next_same f T z)
  intro h
  let H := fun z => ∃ a : T, (reduced f T).SameCycle x a ∧ Arc f T a z
  have hh : H y := by
    refine follow (A := H) ⟨x,.rfl,.start x.property⟩ h ?_
    rintro z ⟨a,ha,ht⟩
    by_cases hm : f z ∈ T
    · have he : Arrival f T a (f z) := ⟨hm,by rwa [symm_apply_apply]⟩
      have hv : reduced f T a = ⟨f z,hm⟩ := Subtype.ext ((next_arrival f a.property).unique he)
      exact ⟨⟨f z,hm⟩,hv ▸ (Perm.sameCycle_apply_right.mpr ha),.start hm⟩
    exact ⟨a,ha,ht.pass hm⟩
  obtain ⟨a,ha,ht⟩ := hh
  exact (show a = y from Subtype.ext (ht.stop y.property)) ▸ ha

theorem point_form (f : Perm α) (q : α → ℝ) :
    self q f = ∑ x, q x * ∑ y, (if f.SameCycle x y then q y else 0) := by
  have hh (x) (_ : x ∈ (univ : Finset α)) := listed f x
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun B hb => ?_
  have ht : univ.filter (fun x => loop f x = B) = B := by
    ext z
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => h ▸ own f z,identify hb⟩
  rw [ht,cost,sq,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter,show univ.filter (f.SameCycle x) = loop f x from rfl,identify hb hx]

theorem cut_sum (h : ∀ z ∉ T, q z = 0) :
    ∑ z : T, q z = ∑ z, q z := by
  rw [← sum_subset (subset_univ T) (fun z _ => h z)]
  exact sum_attach T q

end Mott.Wind.Resolvent
