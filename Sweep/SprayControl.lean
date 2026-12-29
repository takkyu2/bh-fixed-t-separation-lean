module

public import Sweep.SprayDraw

/-! # Comparison with the true signed test, including all forced probes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

variable {w : α → ℝ} {t K η : ℝ}
namespace Fits
variable (h : Fits P w t K η)

def test (w : α → ℝ) (f : Perm α) (y : Toss α) :=
  ∑ i, w i * colour f (marks y) (red w) (red w)ᶜ i

theorem flow_test (f : Perm α) :
    h.draw.law.eval (h.draw.flow f (red w) (red w)ᶜ) ≤
      t * h.draw.law.eval (test w f) + P.card := by
  have hl (y) : h.draw.flow f (red w) (red w)ᶜ y ≤ t * test w f y + P.card := by
    unfold flow test
    rw [← size P,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    let a := colour f (marks y) (red w) (red w)ᶜ i
    have ha : |a| ≤ 1 := (colour_unit _ _ _ _ _).trans (flag_unit _).2
    rw [← mul_assoc t,← sub_le_iff_le_add',← sub_mul,← neg_sub (t * w i)]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans (h.sign i)
  exact (h.draw.law.eval_mono (fun y _ => hl y)).trans_eq (by
    rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_const,h.draw.total,mul_one])

theorem discrepancy (f : Perm α) :
    t^2 * squares (group f) w ≤
      2 * (2 * (∑ i, h.draw.p i) * (t * h.draw.law.eval (test w f) + P.card)
        + ∑ i, h.draw.p i) + 2 * (P.card:ℝ)^2 := by
  let v := fun i => h.draw.p i * signAt (red w) (red w)ᶜ i
  rw [← scale]
  refine (triangle (group f) (fun i => t*w i) v).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ zero_le_two) (mul_le_mul_of_nonneg_left ?_ zero_le_two))
  · exact (h.draw.all_cycles f (red w) (red w)ᶜ _ (group_eq f)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (h.flow_test f)
        (mul_nonneg zero_le_two (sum_nonneg fun i _ => (h.draw.bounds i).1))) _)
  exact (l1 _ _).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    ((sum_le_sum fun i _ => h.sign i).trans_eq (size P)) _)

end Fits
end Spray
end Mott
