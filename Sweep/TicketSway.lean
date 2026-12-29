module

public import Sweep.TicketDrift
public import Sweep.Marked

/-! # Localization of a weight using all occupants at the initial cut -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S} {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Ticket S}

variable {q : Tip S p} {x y : S}

namespace Ticket

omit [DecidableEq S] in
theorem act_changes (D : Ticket S) (q : Tip S p) (k : ℕ) :
    (changeSet k q.2 (D.act q).2).card ≤ 2*k := by
  by_cases ha : D.Active q.1
  · simp only [act,op,ite_eq_left ha]
    exact (exchange_flip _ _ _).changes ha.ne k
  simp [changeSet,act,op,ha]

def Uses (F : ι → Ticket S) (W : ι → Tip S p → ℝ) (k : ℕ) :=
  ∀ i q q', (∀ x ∈ (F i).region,
    Marked.count k x (place q.1) q.2 = Marked.count k x (place q'.1) q'.2) → W i q = W i q'

omit [Fintype ι] in
theorem Uses.flag_le (h : Uses F W k) (i j : ι) (q : Tip S p) :
    flag (W j ((F i).act q) ≠ W j q) ≤
      (((F j).slots q.1 ∩ changeSet k q.2 ((F i).act q).2).card : ℝ) := by
  by_cases hn : W j ((F i).act q) = W j q
  · rw [flag_zero (not_not.mpr hn)]; exact Nat.cast_nonneg _
  rw [flag_one hn]
  suffices ht : ((F j).slots q.1 ∩ changeSet k q.2 ((F i).act q).2).Nonempty by
    exact_mod_cast Nat.succ_le_iff.mpr ht.card_pos
  by_contra hc
  apply hn
  apply h
  intro x hx
  unfold Marked.count
  refine sum_congr rfl fun a _ => ?_
  change (if place q.1 a = x then _ else (0:ℝ)) = _
  by_cases he : place q.1 a = x
  · have hu : Long k q.2 a ↔ Long k ((F i).act q).2 a := by
      by_contra hh
      exact hc ⟨a,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he.symm ▸ hx⟩,
        mem_filter.mpr ⟨mem_univ _,hh⟩⟩⟩
    rw [hu]
  simp only [ite_eq_right he]

theorem Uses.sway (h : Uses F W k) (hK : 0 ≤ K) (hw : ∀ i q, |W i q| ≤ K)
    (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region) :
    Sway (fun i => (F i).act) W K (2*k) := by
  refine ⟨hK,hw,fun i q => ?_⟩
  let U := changeSet k q.2 ((F i).act q).2
  let V := fun j => (F j).slots q.1 ∩ U
  refine (sum_le_sum (fun j _ => h.flag_le i j q)).trans ?_
  rw [← Nat.cast_sum,Nat.cast_le]
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint V := by
    intro j _ l _ hn
    exact (Parcel.slots_disjoint (ha j l hn) q.1).mono inter_subset_left inter_subset_left
  refine le_trans ?_ ((F i).act_changes q k)
  change ∑ j, (V j).card ≤ U.card
  rw [← card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

end Ticket
end Mott
