module

public import Sweep.LengthLaw
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Weak limit of the size-biased cycle law, including its atom at zero -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open PD3 MeasureTheory

namespace Length
variable {a b c x θ ε : ℝ} {k : ℕ} {φ ψ : ℝ → ℝ}

theorem poly (hv : 0 ≤ v) (hg : 0 ≤ g) (hs : SuccessorLaw v g) (p : Polynomial ℝ) :
    Tendsto (probe v g (fun x => p.eval x)) atTop (𝓝 (target (θminus v g) (fun x => p.eval x))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hp' : Continuous (fun x => p.eval x) := p.continuous
    have hq' : Continuous (fun x => q.eval x) := q.continuous
    unfold probe target at *
    simp only [Polynomial.eval_add,evaluate,mul_add,sum_add_distrib,avg_add,
      intervalIntegral.integral_add (hp'.intervalIntegrable ..) (hq'.intervalIntegrable ..)]
    rw [add_add_add_comm]
    exact hp.add hq
  | monomial n r =>
    simp only [Polynomial.eval_monomial]
    have h : probe v g (fun x => r * x ^ n) = fun L => r * probe v g (fun x => x^n) L :=
      funext fun _ => probe_mul .. 
    rw [h,target,intervalIntegral.integral_const_mul,mul_left_comm _ r,← mul_add]
    exact (power hv hg hs n).const_mul r

theorem test_error (hv : 0 ≤ v) (hg : 0 ≤ g) (L : ℕ) [NeZero L]
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x - ψ x| ≤ ε) :
    |probe v g φ L - probe v g ψ L| ≤ ε := by
  rw [probe,probe,← avg_const hv hg ε L]
  apply avg_close hv hg
  intro σ
  rw [evaluate,evaluate,← sum_sub_distrib,← evaluate_const σ ε]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (part_unit C).1]
  exact mul_le_mul_of_nonneg_left (h _ (part_unit C)) (part_unit C).1

theorem target_error (ht : θ ∈ Set.Icc (0:ℝ) 1) (hc : Continuous φ) (hd : Continuous ψ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x - ψ x| ≤ ε) :
    |target θ φ - target θ ψ| ≤ ε := by
  have hi : |∫ x in (0:ℝ)..θ, φ x - ψ x| ≤ ε * θ := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
    · rw [Set.uIoc_of_le ht.1]
      intro x hx; rw [Real.norm_eq_abs]; exact h x ⟨hx.1.le,hx.2.trans ht.2⟩
    rw [sub_zero,abs_of_nonneg ht.1]
  rw [target,target,add_sub_add_comm,← mul_sub,← intervalIntegral.integral_sub
    (hc.intervalIntegrable ..) (hd.intervalIntegrable ..)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h 0 ⟨le_rfl,zero_le_one⟩)
    (sub_nonneg.mpr ht.2)) hi).trans_eq (by ring)

theorem weak (hv : 0 ≤ v) (hg : 0 ≤ g) (ht : θminus v g ∈ Set.Icc (0:ℝ) 1)
    (hs : SuccessorLaw v g) (hc : Continuous φ) :
    Tendsto (probe v g φ) atTop (𝓝 (target (θminus v g) φ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hc.continuousOn
    (ε/3) (by positivity)
  have hb (x) (hx : x ∈ Set.Icc (0:ℝ) 1) := (hp x hx).le
  filter_upwards [Metric.tendsto_nhds.mp (poly hv hg hs p) (ε/3) (by positivity),
    eventually_gt_atTop 0] with L hL hl
  have : NeZero L := ⟨hl.ne'⟩
  have ha := abs_le.mp (test_error hv hg L (φ := fun x => p.eval x) hb)
  have hz := abs_le.mp (target_error ht p.continuous hc hb)
  rw [Real.dist_eq,abs_lt] at hL ⊢
  constructor <;> linarith only [ha,hz,hL]

end Length

end Sweep
