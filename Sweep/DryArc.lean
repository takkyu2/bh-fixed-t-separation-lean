module

public import Sweep.EmptyReach

/-! # Grounding the first vertex on a backward exposure -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {ι α : Type} [DecidableEq ι] [Fintype ι]
  {D : Switches ι α} {c : Toss ι} {Y : Survey α} {P : Finset α} {z v w : α}

variable [DecidableEq α]

structure Dry (Y : Survey α) (g : Perm α) (P : Finset α) (z w : α) : Prop where
  start : Y.starts = {z}
  target : back g z (Y.length g z) = w
  fresh : ¬ Y.locked g z
  dark : ∀ u, Y.locked g u → ¬Live g P u

namespace Dry
variable {g : Perm α} (h : Dry Y g P z w)
include h

theorem misses (hl : Y.locked g v) : v ∉ insert z P := by
  intro hv
  rcases mem_insert.mp hv with rfl|hp
  · exact h.fresh hl
  exact h.dark v hl ⟨v,hp,.rfl⟩

omit [DecidableEq α] in
theorem path : Y.locked g v ↔ asks g z (Y.length g z) v := by
  simp only [Survey.locked,h.start,mem_singleton,exists_eq_left]

theorem before (hn : v ∉ insert w (insert z P)) :
    Y.locked g (g.symm v) ↔ Y.locked g v := by
  rw [h.path,h.path]
  constructor
  · rintro ⟨_|i,hi,hl,ht⟩
    · omega
    have he : back g z i = v := by simpa using congrArg g ht
    have hne : i ≠ 0 := by
      rintro rfl
      rw [back_zero] at he
      exact hn (mem_insert_of_mem (mem_insert.mpr (.inl he.symm)))
    exact ⟨i,by omega,by omega,he⟩
  rintro ⟨i,hi,hl,ht⟩
  have hne : i ≠ Y.length g z := by
    intro he
    rw [he,h.target] at ht
    exact hn (mem_insert.mpr (.inl ht.symm))
  exact ⟨i+1,by omega,by omega,g.injective (by rw [apply_back,ht,apply_symm_apply])⟩

omit [DecidableEq α] in
theorem entry : ¬ Y.locked g (g.symm w) := by
  intro hh
  obtain ⟨i,hi,hl,he⟩ := h.path.mp hh
  let n := Y.length g z
  have h₁ : back g z (n+1) = back g z i := by
    apply g.injective
    rw [apply_back,h.target,he,apply_symm_apply]
  suffices h₂ : back g z (n+1-i) = z from
    h.fresh (h.path.mpr ⟨n+1-i,by unfold n; omega,by unfold n; omega,h₂⟩)
  apply back_injective g i
  change back g (back g z (n+1-i)) i = back g z i
  rw [← back_add,show n+1-i+i = n+1 by unfold n; omega,h₁]

theorem kept (hv : Live g P v) : Kept Y g (insert w (insert z P)) v :=
  ⟨hv.mono (subset_insert _ _ |>.trans (subset_insert _ _)),fun hl => h.dark _ hl hv⟩

end Dry
end Mott

