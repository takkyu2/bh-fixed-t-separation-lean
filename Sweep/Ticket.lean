module

public import Mott.LocalBalance

/-! # Choosing any prescribed occupant at each of two distinct sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} [NeZero p]
  {B : Matrix S S ℝ} {h t r : ℝ} {a c : ℕ} {u : Occ S p} {x y : S}

def slotNo (u : Occ S p) (i : Fin p) : ℕ := ((frame u) i).2.val

def slotAt (u : Occ S p) (x : S) (j : ℕ) :=
  if h : j < number u x then (frame u).symm ⟨x,⟨j,h⟩⟩ else 0

omit [DecidableEq S] in
theorem place_slotAt {j : ℕ} (h : j < number u x) : place u (slotAt u x j) = x := by
  rw [slotAt,dite_eq_left h,place]
  exact congrArg Sigma.fst ((frame u).apply_symm_apply ⟨x,⟨j,h⟩⟩)

omit [DecidableEq S] in
theorem slotNo_at {j : ℕ} (h : j < number u x) : slotNo u (slotAt u x j) = j := by
  rw [slotNo,slotAt,dite_eq_left h,apply_symm_apply]

omit [DecidableEq S] in
theorem slotAt_self (u : Occ S p) (i : Fin p) : slotAt u (place u i) (slotNo u i) = i := by
  have h : slotNo u i < number u (place u i) := ((frame u) i).2.isLt
  rw [slotAt,dite_eq_left h]
  exact (frame u).symm_apply_apply _

structure Ticket (S : Type) extends Parcel S where
  lo : ℕ
  hi : ℕ

namespace Ticket
variable {D E : Ticket S} {d e : PathsIn S T} {z : Strip S p T} {i : Fin p}

def Active (D : Ticket S) (u : Occ S p) :=
  D.lo < number u D.left ∧ D.hi < number u D.right ∧ D.left ≠ D.right

def Touch (D : Ticket S) (u : Occ S p) (i : Fin p) :=
  (place u i = D.left ∧ slotNo u i = D.lo) ∨ (place u i = D.right ∧ slotNo u i = D.hi)

omit [DecidableEq S] [NeZero p] in
theorem Touch.ends (hi : D.Touch u i) : D.Ends (place u i) :=
  hi.imp And.left And.left

omit [DecidableEq S] [NeZero p] in
theorem Touch.inside (hi : D.Touch u i) : place u i ∈ D.region :=
  Parcel.contained hi.ends

omit [DecidableEq S] in
theorem Active.ne (h : D.Active u) : slotAt u D.left D.lo ≠ slotAt u D.right D.hi := by
  intro he
  exact h.2.2 ((place_slotAt h.1).symm.trans
    ((congrArg (place u) he).trans (place_slotAt h.2.1)))

def op (D : Ticket S) (u : Occ S p) : Wiring p :=
  if D.Active u then swap (slotAt u D.left D.lo) (slotAt u D.right D.hi) else 1

def act (D : Ticket S) (q : Tip S p) : Tip S p := (q.1,q.2 * D.op q.1)

omit [DecidableEq S] in
theorem op_same (h : ¬D.Touch u i) : D.op u i = i := by
  rw [op]; split
  next ha =>
    exact swap_apply_of_ne_of_ne
      (fun he => h (.inl (he.symm ▸ And.intro (place_slotAt ha.1) (slotNo_at ha.1))))
      (fun he => h (.inr (he.symm ▸ And.intro (place_slotAt ha.2.1) (slotNo_at ha.2.1))))
  rfl

omit [DecidableEq S] in
theorem op_out (h : place u i ∉ D.region) : D.op u i = i :=
  op_same fun he => h he.inside

omit [DecidableEq S] in
theorem op_in (h : place u i ∈ D.region) : place u (D.op u i) ∈ D.region := by
  by_contra he
  rw [(D.op u).injective (op_out he)] at he
  exact he h

omit [DecidableEq S] in
theorem act_rev (D : Ticket S) : Function.Involutive (D.act (p := p)) := by
  rintro ⟨u,σ⟩
  simp only [act,mul_assoc,op]
  split <;> simp

omit [DecidableEq S] in
theorem act_commute (h : Disjoint D.region E.region) :
    Function.Commute (D.act (p := p)) E.act := by
  rintro ⟨u,σ⟩
  simp only [act,mul_assoc]
  congr 2
  ext i
  simp only [Perm.mul_apply]
  by_cases hi : place u i ∈ D.region
  · rw [op_out (D := E) (disjoint_left.mp h hi),op_out (D := E) (disjoint_left.mp h (op_in hi))]
  rw [op_out hi]
  by_cases hj : place u i ∈ E.region
  · rw [op_out (D := D) (disjoint_right.mp h (op_in hj))]
  rw [op_out hj,op_out hi]

end Ticket
end Mott
