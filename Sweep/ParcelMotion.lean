module

public import Sweep.ParcelLoss

/-! # The fluctuation of the mobile long-cycle mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}


def diff (u : Occ (Site L) p) (C : ℕ) (A B : Weighted (Site L)) (i : Fin p) :=
  test u C A i - test u C B i

def strain (q : Tip (Site L) p) (C a k : ℕ) (θ : ℝ) (A : Weighted (Site L)) :=
  |q.localMass a A - θ| + 2*(q.localMass a A - q.localMass k A) + loss q.1 C A

omit [NeZero L] in
theorem diff_sum (u : Occ (Site L) p) (C : ℕ) (A B : Weighted (Site L))
    (f : Fin p → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, |diff u C A B i| * f i) ≤
      (∑ i, test u C A i * f i) + (∑ i, test u C B i * f i) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans_eq
    (by rw [abs_of_nonneg (test_bounds u C A i).1,abs_of_nonneg (test_bounds u C B i).1])) (hf i)

omit [NeZero L] in
theorem diff_cap (u : Occ (Site L) p) (C : ℕ) (A B : Weighted (Site L)) :
    ∑ i, |diff u C A B i| ≤ 4 := by
  have h := diff_sum u C A B (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at h
  exact h.trans ((add_le_add (total u C A) (total u C B)).trans_eq (by norm_num))

omit [NeZero L] in
theorem stress (hc : 0 < C) (ha : a ≤ k) (q : Tip (Site L) p)
    (θ : ℝ) (A : Weighted (Site L)) :
    |(∑ i, test q.1 C A i * flag (Long k q.2 i)) - θ| +
      (∑ i, test q.1 C A i * (flag (Long a q.2 i) - flag (Long k q.2 i))) ≤
        strain q C a k θ A := by
  have hu : (∑ i, test q.1 C A i * flag (Long k q.2 i)) ≤ q.localMass k A := by
    rw [← counted]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (test_bounds _ _ _ _).2 (flag_nonneg _)
  have hl : q.localMass k A - (∑ i, test q.1 C A i * flag (Long k q.2 i)) ≤ loss q.1 C A := by
    rw [← counted,← sum_sub_distrib]
    refine (sum_le_sum fun i _ => ?_).trans (rest_cost hc q.1 A).1
    rw [← sub_mul]
    exact mul_le_of_le_one_right (rest_nonneg q.1 C A i) (by unfold flag; split <;> norm_num)
  have hv := A.eval_mono fun x _ => q.census_mono ha x
  change q.localMass k A ≤ q.localMass a A at hv
  have hg : (∑ i, test q.1 C A i * (flag (Long a q.2 i) - flag (Long k q.2 i))) ≤
      q.localMass a A - q.localMass k A := by
    rw [← counted,← counted,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (test_bounds _ _ _ _).2
      (sub_nonneg.mpr (flag_mono fun h => long_mono h ha))
  unfold strain
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [hu,hl,hv,hg,le_abs_self (q.localMass a A - θ),
    neg_le_abs (q.localMass a A - θ),loss_nonneg q.1 C A]

omit [NeZero L] in
theorem motion_bound (hc : 0 < C) (ha : a ≤ k) (q : Tip (Site L) p)
    (θ : ℝ) (A B : Weighted (Site L)) :
    Stack.motion (diff q.1 C A B) a k q.2 ≤ strain q C a k θ A + strain q C a k θ B := by
  have ht := diff_sum q.1 C A B (fun i => flag (Long a q.2 i) - flag (Long k q.2 i))
    (fun _ => sub_nonneg.mpr (flag_mono fun h => long_mono h ha))
  have hw : (∑ i, diff q.1 C A B i * flag (Long k q.2 i)) =
      ((∑ i, test q.1 C A i * flag (Long k q.2 i)) - θ) -
      ((∑ i, test q.1 C B i * flag (Long k q.2 i)) - θ) := by
    simp only [diff,sub_mul,sum_sub_distrib,sub_sub_sub_cancel_right]
  rw [Stack.motion,hw]
  exact (add_le_add (abs_sub _ _) ht).trans
    ((add_add_add_comm _ _ _ _).le.trans (add_le_add (stress hc ha q θ A) (stress hc ha q θ B)))

end Mott.Profile
