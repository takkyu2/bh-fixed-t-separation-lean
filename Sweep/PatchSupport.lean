module

public import Sweep.PatchRows

/-! # The embedding preserves every active cell and the total excess -/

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

omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] in
theorem row_idle (p : Row S K) (x : S) : row e p = idle (e x) ↔ p = idle x := by
  simp [idle_iff,row]

omit [DecidableEq S] in
theorem clear_away (z : Film S K n m) (hy : y ∉ Set.range e) (j : Fin (m+1)) :
    Clear (fill e z j) y :=
  fun _ => ⟨layer_away _ _ hy,inward_away _ _ hy⟩

omit [DecidableEq S] in
theorem arrive_away (d : Draw S K) (hy : y ∉ Set.range e) : arrive (layer e d) y = 1 :=
  ((clear_away e (n := 0) (m := 0) (fun _ _ => d) hy 0).unit 0).2

theorem clear_at (z : Film S K n m) (j : Fin (m+1)) (x : S) :
    Clear (fill e z j) (e x) ↔ Clear (z j) x := by
  simp only [Clear,fill,layer_at,row_idle,inward_eq]

theorem support_fill (z : Film S K n m) :
    support (fill e z) = (support z).map (cell e m) := by
  ext ⟨j,y⟩
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x,rfl⟩ := hy
    rw [← cell_apply,Finset.mem_map',cell_apply,mem_support,mem_active,clear_at,mem_support,mem_active]
  simp only [Finset.mem_map,mem_support,mem_active,clear_away e z hy,not_true_eq_false,
    false_iff,not_exists]
  rintro ⟨l,x⟩ ⟨_,he⟩
  exact hy ⟨x,congrArg Prod.snd he⟩

omit [DecidableEq S] [DecidableEq T] in
theorem excess_fill (z : Film S K n m) : excess (fill e z) = excess z := by
  have he := Fintype.sum_of_injective e e.injective
    (fun x => (initial z x : ℤ) - 1) (fun y => (initial (fill e z) y : ℤ) - 1)
    (fun y hy => by simp [initial,beginTape,fill,input_away e _ hy])
    (fun x => by simp [initial,beginTape,fill])
  simpa [excess,sum_sub_distrib] using he.symm

end Mott.Patch

