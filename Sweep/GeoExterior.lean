module

public import Sweep.GeoTerms

/-! # An exterior site has at most four priced offsets to its right -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


def starts (T : Finset ℕ) (k : ℕ) := T.filter fun i => i+k ∈ T

def cap : ℕ → ℕ
  | 0 => 0
  | n+1 => cap n + min 4 n

variable {T : Finset ℕ} {k : ℕ}

theorem starts_insert {i : ℕ} (h : ∀ j ∈ T, i < j) (hk : 0 < k) :
    (starts (insert i T) k).card =
      (starts T k).card + if i+k ∈ T then 1 else 0 := by
  have he : i ∉ T := fun hi => (h _ hi).false
  rw [starts,starts,card_filter,card_filter,sum_insert he,add_comm]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    simp [show j+k ≠ i by have := h _ hj; omega]
  simp [hk.ne']

theorem starts_bound (T : Finset ℕ) (hk : 0 < k) :
    (starts T k).card ≤ T.card - 1 := by
  by_cases h : T.Nonempty
  · have he := max'_mem T h
    have ht : starts T k ⊆ T.erase (T.max' h) := by
      intro j hj
      obtain ⟨hj,hs⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨by have := le_max' _ _ hs; omega,hj⟩
    exact (card_le_card ht).trans_eq (card_erase_of_mem he)
  simp [not_nonempty_iff_eq_empty.mp h,starts]

theorem cap_bound (T : Finset ℕ) :
    ∑ k ∈ gaps, (starts T k).card ≤ cap T.card := by
  induction T using induction_on_min with
  | empty => simp [starts,cap]
  | insert i T hi ih =>
    have he : i ∉ T := fun h => (hi _ h).false
    rw [card_insert_of_notMem he,cap,sum_congr rfl (fun k hk => starts_insert hi (gap_pos hk)),
      sum_add_distrib,← card_filter]
    refine Nat.add_le_add ih (le_min ?_ ?_)
    · exact (card_filter_le _ _).trans (by decide)
    exact card_le_card_of_injOn (fun k => i+k) (fun k h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Nat.add_left_cancel h)

def chance (h t : ℕ) : ℝ :=
  q^h + h*p*q^(h-1) + t*p^2*q^(h-2)/2

set_option maxHeartbeats 2400000 in
theorem numerical {h t : ℕ} (hh : h ≤ 6) (ht : t ≤ h-1) :
    chance h t ≤ a^t * b^(cap h-t) := by
  have ht' : t ≤ 5 := by omega
  interval_cases h <;> interval_cases t <;> norm_num [chance,p,q,a,b,cap] at ht ⊢

variable {S : Type} {f : ℕ → S} {u : S}

theorem outside (hs : T.card ≤ 6)
    (h : ∀ k ∈ gaps, links f u T k = starts T k) :
    chance T.card (starts T 2).card ≤ bill f u T := by
  have ht := starts_bound T (show 0 < 2 by decide)
  have hf := cap_bound T
  rw [bill,prod_congr rfl (fun k hk => congrArg (fun j => mid k ^ (j:Finset ℕ).card) (h k hk))]
  norm_num [gaps,mid] at hf ⊢
  refine (numerical hs ht).trans ?_
  rw [← pow_add,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num [b]) (by norm_num [b])
    (by omega)) (pow_nonneg (by norm_num [a]) _)

end Sweep.Geo
