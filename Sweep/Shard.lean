module

public import Sweep.QuartResult
public import Sweep.VisitArc

/-! # Half-open segments labeled by their starting state -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


def shard (f : Perm α) (P : Finset α) (x : α) := univ.filter (Arc f P x)

theorem mem_shard : y ∈ shard f P x ↔ Arc f P x y :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem shard_self (f : Perm α) (hx : x ∈ P) : x ∈ shard f P x :=
  mem_shard.mpr (.start hx)

theorem shard_subset (f : Perm α) (P : Finset α) (x : α) :
    shard f P x ⊆ mesh f P := fun _ hy => mem_mesh.mpr (mem_shard.mp hy).live

theorem shard_pair (hx : x ∈ P) (f : Perm α) :
    shard f P x = shard f {x,nextPin f P x} x := by
  ext z
  rw [mem_shard,mem_shard]
  constructor
  · intro h
    induction h with
    | start => exact .start (by simp)
    | pass _ h ih =>
      exact ih.pass fun ht => h ((mem_insert.mp ht).elim (fun he => he ▸ hx)
        (fun he => mem_singleton.mp he ▸ next_mem f hx))
  intro h
  induction h with
  | start => exact .start hx
  | @pass y _ hn ih =>
    refine ih.pass fun h => hn ?_
    apply mem_insert_of_mem
    exact mem_singleton.mpr ((show Arrival f P x (f y) from ⟨h,by simpa using ih⟩).unique
      (next_arrival f hx))

theorem shard_one (f : Perm α) (x : α) : shard f {x} x = loop f x := by
  ext z
  rw [mem_shard,mem_loop]
  refine ⟨Arc.same,fun h => ?_⟩
  obtain ⟨u,hu⟩ := (show Live f {x} z from ⟨x,mem_singleton_self _,h⟩).arc
  rwa [mem_singleton.mp hu.mem] at hu

theorem shard_next (hy : y ∈ shard f P x) :
    nextPin f (insert y P) y = nextPin f P x := by
  have hr := mem_shard.mp hy
  have he := Marks.upstream hr
  have hh := next_arrival f (mem_insert_self y P)
  have h₀ := next_mem_pins (shard_subset _ _ _ hy)
  have hc : Arc f.symm P (nextPin f (insert y P) y) (f y) := by
    have hi := hh.flip.2
    change Arc f.symm (insert y P) (nextPin f (insert y P) y) (f y) at hi
    generalize f y = z at hi ⊢
    induction hi with
    | start => exact .start h₀
    | pass _ hn ih => exact ih.pass fun h => hn (mem_insert_of_mem h)
  exact hc.unique he

theorem shard_flow (f : Perm α) (_hx : x ∈ P) (q : α → ℝ) :
    arc f P q (nextPin f P x) = flow q (shard f P x) := by
  rw [arc,← sum_filter,flow]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext y
  rw [mem_filter]
  refine ⟨fun ⟨hy,h⟩ => ?_,fun hy => ⟨shard_subset _ _ _ hy,shard_next hy⟩⟩
  obtain ⟨a,ha⟩ := (mem_mesh.mp hy).arc
  rw [shard_next (mem_shard.mpr ha)] at h
  exact mem_shard.mpr ((nextPin f P).injective h ▸ ha)

theorem shard_sum (f : Perm α) (P : Finset α) (q : α → ℝ) :
    arcPower f P q = ∑ x ∈ P, flow q (shard f P x)^2 := by
  refine (sum_bij (s := P) (t := P) (f := fun x => flow q (shard f P x)^2)
    (g := fun x => arc f P q x ^ 2) (fun x _ => nextPin f P x)
    (fun _ => next_mem f) (fun _ _ _ _ h => (nextPin f P).injective h) ?_
    (fun _ hx => by rw [shard_flow f hx])).symm
  intro y hy
  exact ⟨_,next_mem f.symm hy,(next_arrival _ (next_mem f.symm hy)).unique
    (next_arrival f.symm hy).flip⟩

end Mott.Wind.Resolvent
