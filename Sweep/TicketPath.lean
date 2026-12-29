module

public import Sweep.Ticket

/-! # Exchanging the two selected trajectories without moving their co-occupants -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} [NeZero p]
  {B : Matrix S S ℝ} {h t r : ℝ} {a c : ℕ} {u : Occ S p} {x y : S}

namespace Ticket
open Parcel (factor kinetic action atSlot atSlot_col finish_column number_congr)
variable {D E : Ticket S} {d e : PathsIn S T} {z : Strip S p T} {i : Fin p}

def put (D : Ticket S) (d : PathsIn S T) (z : Strip S p T) : Strip S p T :=
  (D.act z.1,fun j i => if D.Touch z.1.1 i then D.patch d j (place z.1.1 i) (z.2 j i)
    else z.2 j i)

@[simp] theorem put_occ (D : Ticket S) (d : PathsIn S T) (z : Strip S p T) :
    (D.put d z).1.1 = z.1.1 := rfl

theorem put_rev (D : Ticket S) (d : PathsIn S T) : Function.Involutive (D.put (p := p) d) := by
  intro z
  refine Prod.ext (D.act_rev z.1) ?_
  funext j i
  by_cases h : D.Touch z.1.1 i
  · simp only [put,act,ite_eq_left h]
    exact D.patch_rev d j _ _
  simp only [put,act,ite_eq_right h]

theorem put_commute (h : Disjoint D.region E.region) (d e : PathsIn S T) :
    Function.Commute (D.put (p := p) d) (E.put e) := by
  intro z
  refine Prod.ext (act_commute h z.1) ?_
  funext j i
  by_cases hi : D.Touch z.1.1 i
  · have hn : ¬E.Touch z.1.1 i := fun he => disjoint_left.mp h hi.inside he.inside
    simp only [put,act,hn,ite_false]
  simp only [put,act,hi,ite_false]

theorem column_same (hi : ¬D.Touch z.1.1 i) (d : PathsIn S T) :
    Parcel.column (D.put d z) i = Parcel.column z i := by
  funext j
  simp only [put,Parcel.column,ite_eq_right hi]

theorem quiet_iff (h : Disjoint D.region E.region) (d : PathsIn S T) (z : Strip S p T) :
    E.Quiet (D.put d z) ↔ E.Quiet z := by
  have he (i) (hi : E.Ends (place z.1.1 i)) : Parcel.column (D.put d z) i = Parcel.column z i :=
    column_same (fun hc => disjoint_left.mp h hc.inside (Parcel.contained hi)) d
  simp only [Parcel.Quiet,put_occ]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [he _ hi]

theorem first_column (hq : D.Quiet z) (ha : D.Active z.1.1) (d : PathsIn S T) :
    Parcel.column (D.put d z) (slotAt z.1.1 D.left D.lo) = d.1 := by
  have hi := place_slotAt ha.1
  have hh := hq _ (.inl hi)
  have ht : D.Touch z.1.1 (slotAt z.1.1 D.left D.lo) := .inl ⟨hi,slotNo_at ha.1⟩
  funext j
  simp only [put,Parcel.column,ite_eq_left ht]
  change D.patch _ _ _ (Parcel.column z _ j) = _
  rw [hh,hi,Parcel.patch,ite_eq_left rfl,swap_apply_left]

theorem second_column (hq : D.Quiet z) (ha : D.Active z.1.1) (d : PathsIn S T) :
    Parcel.column (D.put d z) (slotAt z.1.1 D.right D.hi) = d.2 := by
  have hi := place_slotAt ha.2.1
  have hh := hq _ (.inr hi)
  have ht : D.Touch z.1.1 (slotAt z.1.1 D.right D.hi) := .inr ⟨hi,slotNo_at ha.2.1⟩
  funext j
  simp only [put,Parcel.column,ite_eq_left ht]
  change D.patch _ _ _ (Parcel.column z _ j) = _
  rw [hh,hi,Parcel.patch,ite_eq_right ha.2.2.symm,ite_eq_left rfl,swap_apply_left]

theorem put_unique (ha : D.Active z.1.1) (hd : D.Quiet (D.put d z)) (he : D.Quiet (D.put e z)) :
    d = e := by
  have h₁ (f : PathsIn S T) (hf : D.Quiet (D.put f z)) : Parcel.column z (slotAt z.1.1 D.left D.lo) = f.1 := by
    simpa only [put_rev D f z,put_occ] using first_column hf ha f
  have h₂ (f : PathsIn S T) (hf : D.Quiet (D.put f z)) : Parcel.column z (slotAt z.1.1 D.right D.hi) = f.2 := by
    simpa only [put_rev D f z,put_occ] using second_column hf ha f
  exact Prod.ext ((h₁ d hd).symm.trans (h₁ e he)) ((h₂ d hd).symm.trans (h₂ e he))

omit [DecidableEq S] in
theorem selected {j : ℕ} (h : place u i = x ∧ slotNo u i = j) : i = slotAt u x j := by
  rw [← h.1,← h.2,slotAt_self]

theorem finish_put (ha : D.Active z.1.1) (hq : D.Quiet z) (hd : d ∈ D.menu T) :
    Steps.finish (place z.1.1) (D.put d z).2 = Steps.finish (place z.1.1) z.2 ∘ D.op z.1.1 := by
  funext i
  rw [← put_occ D d z,finish_column,put_occ,Function.comp_apply,finish_column z]
  by_cases hi : D.Touch z.1.1 i
  · rcases hi with hi|hi
    · rw [selected hi,first_column hq ha d,place_slotAt ha.1,
        (Parcel.mem_menu.mp hd).1.2,op,ite_eq_left ha,swap_apply_left,
        hq _ (.inr (place_slotAt ha.2.1)),place_slotAt ha.2.1,Steps.finish,Steps.at_const]
    rw [selected hi,second_column hq ha d,place_slotAt ha.2.1,
      (Parcel.mem_menu.mp hd).2.2,op,ite_eq_left ha,swap_apply_right,
      hq _ (.inl (place_slotAt ha.1)),place_slotAt ha.1,Steps.finish,Steps.at_const]
  rw [column_same hi,op_same hi]

end Ticket
end Mott
