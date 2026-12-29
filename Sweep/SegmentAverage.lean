module

public import Sweep.SegmentPower

/-! # Simultaneous control of complete cycles and all excursions with forced pins -/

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


theorem segment_diff (f : Perm α) {I : Finset α} (hi : Segment f I) :
    t^2 * (∑ i ∈ I, w i)^2 ≤ 8 * (∑ i, h.draw.p i) *
      (t * h.draw.law.eval (test w f) + P.card) + 36 + 2 * (P.card:ℝ)^2 := by
  let v := fun i => h.draw.p i * signAt (red w) (red w)ᶜ i
  have he : |t*(∑ i ∈ I, w i) - ∑ i ∈ I, v i| ≤ P.card := by
    rw [mul_sum,← sum_sub_distrib,← size P]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h.sign i).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => flag_nonneg _))
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  have hd := (h.draw.segment_power f (red w) (red w)ᶜ hi).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (h.flow_test f)
      (mul_nonneg (by norm_num) (sum_nonneg fun i _ => (h.draw.bounds i).1))) _)
  have hp := sq_nonneg (t*(∑ i ∈ I, w i) - 2*∑ i ∈ I, v i)
  unfold v at hs hp
  linarith only [hs,hp,hd]

theorem focus_diff (f : Perm α) :
    t^2 * focus f w ≤
      2 * (2 * (∑ i, h.draw.p i) * (t * h.draw.law.eval (test w f) + P.card)
        + ∑ i, h.draw.p i) + 2 * (P.card:ℝ)^2 + 1 := by
  have ht : 0 < t^2 := pow_pos h.rate _
  rw [focus,← le_div_iff₀' ht]
  refine max_le ((le_div_iff₀' ht).mpr ((h.discrepancy f).trans (by linarith))) ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 36),div_mul_eq_mul_div]
  refine peak_le fun I hi => (le_div_iff₀' ht).mpr ?_
  have ha : 0 ≤ ∑ i, h.draw.p i := sum_nonneg fun i _ => (h.draw.bounds i).1
  have hb := (h.draw.flow_pos f (red w) (red w)ᶜ).trans (h.flow_test f)
  linarith only [ha,mul_nonneg ha hb,sq_nonneg (P.card:ℝ),h.segment_diff f hi]

omit [Fintype α] [DecidableEq α] in
theorem account_focus {q a b z X : ℝ}
    (ht : 0 < t) (hk : 0 ≤ K) (hx : 0 ≤ X) (he : 0 < η) (hu : η ≤ 1)
    (hi : 1 ≤ t*η) (hp : q ≤ t*η) (hp' : 0 ≤ q)
    (ha : 0 ≤ a) (ha' : a ≤ t*(K+1)) (hb : b ≤ X)
    (hz : t^2 * z ≤ 2 * (2*a*(t*b+q)+a)+2*q^2+1) :
    z ≤ 10*(K+1)*(X+η) := by
  have he' : t*b+q ≤ t*(X+η) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hb ht.le) hp
  have hf := mul_le_mul_of_nonneg_left he' (mul_nonneg zero_le_two ha)
  have hg := hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' zero_le_two)
    (by positivity : 0 ≤ t * (X+η)))
  have hl : a ≤ t*(K+1)*(t*η) := ha'.trans (le_mul_of_one_le_right (by positivity) hi)
  have hw : q^2 ≤ t*(K+1)*(t*η) := by
    rw [sq]
    exact mul_le_mul (hp.trans (mul_le_mul_of_nonneg_left (by linarith only [hk,hu]) ht.le))
      hp hp' (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  have ht' : 1 ≤ t := hi.trans (mul_le_of_le_one_right ht.le hu)
  have hn : 1 ≤ t*(K+1)*(t*η) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ht' (by linarith)) hi
  linarith only [hz,hg,hl,hw,hn,show 0 ≤ t^2*(K+1)*X by positivity,
    show 0 ≤ t^2*(K+1)*η by positivity]

theorem average_focus {Ω : Type} (Q : Weighted Ω) (hq : Q.total = 1)
    (G : Ω → Perm α) {X : ℝ} (hx : 0 ≤ X)
    (hb : h.draw.law.eval (fun y => Q.eval (fun ω => test w (G ω) y)) ≤ X) :
    Q.eval (fun ω => focus (G ω) w) ≤ 10*(K+1)*(X+η) := by
  have hv := Q.eval_mono fun ω _ => h.focus_diff (G ω)
  rw [Weighted.eval_mul,Weighted.eval_add,Weighted.const_eval _ hq,Weighted.eval_add,Weighted.eval_mul,Weighted.eval_add,Weighted.eval_mul,
    Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ hq,Weighted.const_eval _ hq,
    Weighted.const_eval _ hq] at hv
  rw [Q.eval_swap h.draw.law (fun ω => test w (G ω))] at hv
  exact account_focus h.rate h.cap hx h.positive h.small h.amount h.forced (Nat.cast_nonneg _)
    (sum_nonneg fun i _ => (h.draw.bounds i).1) h.total_p hb hv

end Fits
end Spray
end Mott
