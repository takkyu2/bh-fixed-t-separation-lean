module

public import Sweep.PatchSupport

/-! # Every film supported in the subregion comes from a unique smaller film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  {K n m : ℕ} [NeZero K] (e : S ↪ T)
  {z : Film S K n m} {u : Film T K n m} {D : Finset S}
  {A : Matrix S S ℝ} {B : Matrix T T ℝ} {x : S} {y : T}

omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] [NeZero K] in
theorem inverse_row {p : Row T K} (f : T → S)
    (h : ∀ i, e (f (p.2 i)) = p.2 i) : row e (row f p) = p := by
  cases p with
  | mk k v => exact congrArg (Sigma.mk k) (funext h)

omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] in
theorem fill_injective [Nonempty S] : Function.Injective (fill e (K := K) (n := n) (m := m)) := by
  have hi := Function.leftInverse_invFun e.injective
  have he (z : Film S K n m) (j i x) :
      row (Function.invFun e) (fill e z j i (e x)) = z j i x := by
    rw [fill,layer_at]
    rcases z j i x with ⟨k,v⟩
    exact congrArg (Sigma.mk k) (funext fun a => hi (v a))
  intro z z' h
  funext j i x
  exact (he z j i x).symm.trans (by rw [h,he])

def embed [Nonempty S] (K n m : ℕ) [NeZero K] : Film S K n m ↪ Film T K n m :=
  ⟨fill e,fill_injective e⟩

omit [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
@[simp] theorem embed_apply [Nonempty S] (z : Film S K n m) :
    embed e K n m z = fill e z := rfl

theorem support_preimage [Nonempty S] {E : Finset (Cell S m)}
    (hu : support u ⊆ E.map (cell e m)) :
    ∃ z : Film S K n m, support z ⊆ E ∧ fill e z = u := by
  have hr {j y} (hy : (j,y) ∈ support u) : y ∈ Set.range e := by
    obtain ⟨⟨l,x⟩,_,he⟩ := Finset.mem_map.mp (hu hy)
    exact ⟨x,congrArg Prod.snd he⟩
  let z : Film S K n m := fun j i x => row (Function.invFun e) (u j i (e x))
  have he : fill e z = u := by
    funext j i y
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hy
      rw [fill,layer_at]
      refine inverse_row e _ fun k => ?_
      have hh : (u j i (e x)).2 k ∈ Set.range e := by
        by_cases ha : (u j i (e x)).2 k = e x
        · exact ⟨x,ha.symm⟩
        exact hr (hop_active ha).2
      obtain ⟨a,ha⟩ := hh
      rw [← ha,Function.leftInverse_invFun e.injective a]
    have hc : Clear (u j) y := not_active.mp fun ha => hy (hr (mem_support.mpr ha))
    rw [fill,layer_away e _ hy,(hc i).1]
  refine ⟨z,?_,he⟩
  rw [← he,support_fill] at hu
  exact Finset.map_subset_map.mp hu

end Mott.Patch

