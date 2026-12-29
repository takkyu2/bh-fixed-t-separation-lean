module

public import Sweep.TicketPath

/-! # Kinetic weights and the change in local energy for a pair of slots -/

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

theorem kinetic_put (ha : D.Active z.1.1) (hq : D.Quiet z) (hB : ∀ x, B x x = 0)
    (d : PathsIn S T) :
    ∏ i, kinetic B t (D.put d z) i = D.raw B t d * ∏ i, kinetic B t z i := by
  let i := slotAt z.1.1 D.left D.lo
  let k := slotAt z.1.1 D.right D.hi
  have hi := place_slotAt ha.1
  have hk := place_slotAt ha.2.1
  have hm : k ∈ univ.erase i := mem_erase.mpr ⟨ha.ne.symm,mem_univ _⟩
  have hl : ∏ j ∈ (univ.erase i).erase k, kinetic B t (D.put d z) j =
      ∏ j ∈ (univ.erase i).erase k, kinetic B t z j := by
    refine prod_congr rfl fun j hj => ?_
    have hn : ¬D.Touch z.1.1 j := by
      rintro (he|he)
      · exact (mem_erase.mp (mem_erase.mp hj).2).1 (selected he)
      exact (mem_erase.mp hj).1 (selected he)
    rw [kinetic,put_occ,column_same hn]; rfl
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (kinetic B t z) (mem_univ i),
    ← mul_prod_erase _ _ hm,← mul_prod_erase _ (kinetic B t z) hm,hl,
    hq.still hB (.inl hi),hq.still hB (.inr hk),one_mul,one_mul]
  unfold i k
  rw [kinetic,put_occ,first_column hq ha,hi,kinetic,put_occ,second_column hq ha,hk,
    ← mul_assoc,Parcel.raw]

theorem atSlot_same (hi : ¬D.Touch z.1.1 i) (d : PathsIn S T) (j : Fin T) :
    atSlot (D.put d z) j i = atSlot z j i := by
  rw [atSlot_col,column_same hi,put_occ,atSlot_col]

theorem reset_slot (hq : D.Quiet z) (d : PathsIn S T) (j : Fin T) :
    D.reset z.1.1 (atSlot (D.put d z) j) = atSlot z j := by
  funext i
  rw [Parcel.reset]
  split
  next hi => rw [atSlot_col z,hq _ hi,Steps.start,Steps.at_const]
  next hi => exact atSlot_same (fun h => hi h.ends) d j

theorem same_out (hd : d ∈ D.menu T) (hx : x ∉ D.region) (z : Strip S p T)
    (j : Fin T) (i : Fin p) :
    atSlot (D.put d z) j i = x ↔ atSlot z j i = x := by
  by_cases hi : D.Touch z.1.1 i
  · unfold atSlot Steps.start
    generalize j.castSucc = k
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      simp only [put,Steps.atStep, Fin.cons_succ,ite_eq_left hi]
      nth_rw 1 [← Parcel.patch_out hd hx k (place z.1.1 i)]
      exact (D.patch d k _).injective.eq_iff
  rw [atSlot_same hi]

theorem load_same (h : Disjoint D.region E.region) (hd : d ∈ D.menu T)
    (t : ℝ) (z : Strip S p T) : E.load t (D.put d z) = E.load t z := by
  unfold Parcel.load
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun x hx => ?_
  rw [number_congr (same_out hd (disjoint_right.mp h hx) z j)]

theorem extra_same (ha : Disjoint D.region E.region) (hd : d ∈ D.menu T)
    (h : ℝ) (z : Strip S p T) : E.extra h (D.put d z) = E.extra h z := by
  unfold Parcel.extra Parcel.Local
  refine sum_congr rfl fun j _ => congrArg₂ (· - ·) ?_ ?_
  · refine sum_congr rfl fun x hx => ?_
    rw [number_congr (same_out hd (disjoint_right.mp ha hx) z j)]
  refine sum_congr rfl fun x hx => congrArg (atom h) (number_congr fun i => ?_)
  rw [put_occ,Parcel.reset,Parcel.reset]
  split
  · rfl
  exact same_out hd (disjoint_right.mp ha hx) z j i

theorem extra_put (hq : D.Quiet z) (hd : d ∈ D.menu T) (h : ℝ) :
    D.extra h (D.put d z) = action h (D.put d z) - action h z := by
  rw [Parcel.extra,action,action,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [put_occ,reset_slot hq,Parcel.Local,Parcel.Local,diagonalEnergy,diagonalEnergy,
    ← sum_sub_distrib,← sum_sub_distrib]
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  rw [number_congr (same_out hd hx z j),sub_self]

theorem local_inc (hq : D.Quiet z) (hh : |h| ≤ 3/8)
    (d : PathsIn S T) (j : Fin T) :
    D.Local h (atSlot (D.put d z) j) - D.Local h (D.reset z.1.1 (atSlot (D.put d z) j)) ≤
      4 * (∑ x ∈ D.region, (number (occupation (atSlot z j)) x : ℝ)) + 2 * D.region.card := by
  rw [reset_slot hq,Parcel.Local,Parcel.Local,← sum_sub_distrib,mul_sum,mul_comm 2,
    ← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun x _ => Parcel.atom_inc hh (Parcel.two_positions (slotAt z.1.1 D.left D.lo)
    (slotAt z.1.1 D.right D.hi) (fun k hi hk => atSlot_same ?_ d j) x)
  rintro (he|he)
  · exact hi (selected he)
  exact hk (selected he)

theorem extra_bound (hq : D.Quiet z) (hh : |h| ≤ 3/8)
    (hl : D.load t z ≤ 1) (ht : 0 ≤ t) (ht' : t*T*D.region.card ≤ 1)
    (d : PathsIn S T) : t*D.extra h (D.put d z) ≤ 6 := by
  rw [Parcel.extra,put_occ]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => local_inc hq hh d j) ht).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold Parcel.load at hl
  linarith only [hl,ht']

end Ticket
end Mott
