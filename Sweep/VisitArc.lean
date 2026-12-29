module

public import Sweep.Visit
public import Mott.Affected

/-! # Crossing two stopped prefixes exchanges exactly their successor pins -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {α : Type} {f g h : Perm α} {i j x y : α} {A B : α → Prop} {n : ℕ}

variable {P : Finset α} {a b z : α} {k l : ℕ}


theorem Reach.arc (h : Reach f P x k) (hx : x ∈ P) : Arc f P x ((f^k) x) := by
  induction k with
  | zero => exact .start hx
  | succ k ih =>
    have hh := h _ (Nat.succ_pos k) le_rfl
    rw [pow_succ',Perm.mul_apply] at hh ⊢
    exact (ih (h.shorter k.le_succ)).pass hh

theorem start_mem :
    z ∈ start f P n x ↔ ∃ k, k < n ∧ Reach f P x k ∧ (f^k) x = z := by
  simp [start,and_assoc]

theorem has_arc (hx : x ∈ P) (ha : a ∈ start f P n x) : Arc f P x a := by
  obtain ⟨_,_,hr,rfl⟩ := start_mem.mp ha
  exact hr.arc hx

theorem separate (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) :
    Disjoint (start f P n x) (start f P n y) :=
  disjoint_left.mpr fun _ h h' => hn ((has_arc hx h).unique (has_arc hy h'))

theorem backwards (h : FlipAt f g a b) : FlipAt f.symm g.symm (f a) (f b) := by
  constructor
  · rw [← h.second,symm_apply_apply]; simp
  · rw [← h.first,symm_apply_apply]; simp
  intro i hi hj
  apply g.injective
  rw [apply_symm_apply,h.other _ (fun e => hi ((f.apply_symm_apply i).symm.trans
    (congrArg f e))) (fun e => hj ((f.apply_symm_apply i).symm.trans (congrArg f e))),
    apply_symm_apply]

variable [Finite α]

theorem upstream (h : Arc f P x a) : Arc f.symm P (nextPin f P x) (f a) := by
  have hl : Live f.symm P (f a) := ⟨x,h.mem,by
    rw [show f.symm = f⁻¹ from rfl, Perm.sameCycle_inv,Perm.sameCycle_apply_right]
    exact h.same⟩
  obtain ⟨i,hi⟩ := hl.arc
  have hu : Arrival f.symm P i x := ⟨h.mem,h.reverse hi⟩
  rw [(next_arrival f h.mem).unique hu.flip]
  exact hi

theorem rerouted (h : FlipAt f g a b) (ha : Arc f P x a) (hb : Arc f P y b)
    (hn : x ≠ y) : nextPin g P x = nextPin f P y := by
  have hf := h.arc_fixed ha hb hn
  have hg := (backwards h).swap.arc_fixed (upstream hb) (upstream ha)
    ((nextPin f P).injective.ne hn.symm)
  rw [← h.first] at hg
  exact (next_arrival g ha.mem).unique
    (show Arrival g.symm P (nextPin f P y) x from ⟨ha.mem,hf.reverse hg⟩).flip

theorem uncrossed (h : FlipAt f g a b) (ha : Arc f P x a) (hb : Arc f P y b)
    (hx : z ≠ x) (hy : z ≠ y) : nextPin g P z = nextPin f P z := by
  symm
  refine h.next_fixed ?_
  intro hh
  rcases mem_users.mp hh with he|he
  · exact hx (he.unique ha)
  exact hy (he.unique hb)

end Mott.Marks
