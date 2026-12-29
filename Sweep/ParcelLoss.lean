module

public import Sweep.Parcel

/-! # Linear and quadratic errors from bounding only the test weights -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}


def rest (u : Occ (Site L) p) (C : ℕ) (A : Weighted (Site L)) (i : Fin p) :=
  light u A i - test u C A i

omit [NeZero L] in
theorem rest_nonneg (u : Occ (Site L) p) (C : ℕ) (A : Weighted (Site L)) (i : Fin p) :
    0 ≤ rest u C A i := sub_nonneg.mpr (test_bounds u C A i).2

omit [NeZero L] in
theorem rest_cost (hc : 0 < C) (u : Occ (Site L) p) (A : Weighted (Site L)) :
    (∑ i, rest u C A i) ≤ loss u C A ∧ (∑ i, rest u C A i)^2 ≤ loss u C A := by
  have he : 0 ≤ energy u A := A.eval_nonneg fun _ _ => sq_nonneg _
  have hn : 0 ≤ ∑ i, rest u C A i := sum_nonneg fun _ _ => rest_nonneg _ _ _ _
  have hm : ∑ i, rest u C A i ≤ stock u A := by
    rw [← lights]
    exact sum_le_sum fun i _ => sub_le_self _ (test_bounds u C A i).1
  have hp : (0:ℝ) < C := by positivity
  by_cases hs : stock u A ≤ 2
  · have ht : ∑ i, rest u C A i ≤ 1/C * energy u A := by
      have hh (i : Fin p) : rest u C A i ≤ light u A i * ((1/C) * number u (place u i)) := by
        have h := positive u A i
        unfold rest test
        split
        · rw [sub_self]; positivity
        next h' =>
          rw [sub_zero,one_div,← div_eq_inv_mul]
          exact le_mul_of_one_le_right h ((one_le_div hp).mpr
            (Nat.cast_le.mpr (le_of_not_ge (fun ht => h' ⟨hs,ht⟩))))
      refine (sum_le_sum fun i _ => hh i).trans_eq ?_
      rw [transfer,energy,← A.eval_mul]
      refine A.eval_congr fun s _ => ?_
      calc
        _ = ∑ _i ∈ seatsAt u s, ((1:ℝ)/C) * number u s :=
          sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,seats_count]; ring
    unfold loss
    rw [show 2/C*energy u A = 2*(1/C*energy u A) by ring]
    have := hm.trans hs
    constructor <;> nlinarith [sq_nonneg (stock u A - 1)]
  have ho : 0 ≤ 2/C * energy u A := by positivity
  unfold loss
  constructor <;> nlinarith

end Mott.Profile
