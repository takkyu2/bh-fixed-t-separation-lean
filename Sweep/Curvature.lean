module

public import Sweep.Identities

/-! # Two-sided helicity curvature for the full nonnegative coupling axis -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem weighted_bound (_hl : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (i : Axis) (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ max |x| (x ^ 2)) (n : ℕ) :
    ‖∑ h : History L n, mass v g h * f (W h.2.2 i)‖ ≤ majorant L v g n := by
  refine estimate hv hg (fun _ (h : History L _) => f (W h.2.2 i)) ?_ n
  intro m h
  refine (hf _).trans (max_le ?_ ?_)
  · exact (abs_wind _ _).trans (Mott.index_four m).1
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_wind _ _) 2).trans (Mott.index_four m).2

def cosineBlock (L : ℕ) (v g : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ h : History L n, mass v g h * Real.cos (φ * W h.2.2 i)

def sineBlock (L : ℕ) (v g : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ h : History L n, mass v g h * (-(Real.sin (φ * W h.2.2 i)) * W h.2.2 i)

def secondBlock (L : ℕ) (v g : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ h : History L n, mass v g h *
    (-Real.cos (φ * W h.2.2 i) * (W h.2.2 i : ℝ) ^ 2)

def sineSeries (L : ℕ) (v g : ℝ) (i : Axis) (φ : ℝ) : ℝ := ∑' n, sineBlock L v g i n φ

theorem cosine_deriv (L : ℕ) (v g : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) :
    HasDerivAt (cosineBlock L v g i n) (sineBlock L v g i n φ) φ := by
  unfold cosineBlock sineBlock
  apply HasDerivAt.fun_sum
  intro h _
  simpa using (((hasDerivAt_id' φ).mul_const (W h.2.2 i : ℝ)).cos.const_mul (mass v g h))

theorem sine_deriv (L : ℕ) (v g : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) :
    HasDerivAt (sineBlock L v g i n) (secondBlock L v g i n φ) φ := by
  unfold sineBlock secondBlock
  apply HasDerivAt.fun_sum
  intro h _
  let w := (W h.2.2 i : ℝ)
  simpa [w, sq, mul_assoc] using
    ((((hasDerivAt_id' φ).mul_const w).sin.neg.mul_const w).const_mul (mass v g h))

theorem sine_bound (hL : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (i : Axis) (n : ℕ) (φ : ℝ) :
    ‖sineBlock L v g i n φ‖ ≤ majorant L v g n := by
  apply weighted_bound hL hv hg i (fun x => -Real.sin (φ * x) * x) _ n
  intro x
  rw [abs_mul, abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (le_max_left _ _)

theorem second_bound (hL : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (i : Axis) (n : ℕ) (φ : ℝ) :
    ‖secondBlock L v g i n φ‖ ≤ majorant L v g n := by
  apply weighted_bound hL hv hg i (fun x => -Real.cos (φ * x) * x ^ 2) _ n
  intro x
  rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg x)]
  exact (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)).trans (le_max_right _ _)

theorem sine_zero (L : ℕ) (v g : ℝ) (i : Axis) : sineSeries L v g i 0 = 0 := by
  simp [sineSeries, sineBlock]

theorem sineSeries_deriv_zero (hL : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) :
    HasDerivAt (sineSeries L v g i) (-total v g i L) 0 := by
  have h0 : Summable fun n => sineBlock L v g i n 0 := by
    simp [sineBlock]
  have hd := hasDerivAt_tsum (g := sineBlock L v g i) (g' := secondBlock L v g i)
    (majorant_summable L hv hg) (sine_deriv L v g i) (second_bound hL hv hg i) h0 0
  simpa [secondBlock, total, sineSeries, ← tsum_neg, ← sum_neg_distrib] using! hd

theorem Z_zero_twist (hL : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) :
    (twistZ L v g i 0).re = Z L v g := by
  have h := cos_characteristic hL hv hg i 0
  simp only [zero_mul, Real.cos_zero, mul_one] at h
  exact (div_eq_one_iff_eq (Z_pos L hv hg).ne').mp (h.unique (mass_sum hv hg L))

theorem Z_deriv (hL : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (φ : ℝ) :
    HasDerivAt (fun t => (twistZ L v g i t).re) (Z L v g * sineSeries L v g i φ) φ := by
  have h0 : Summable fun n => cosineBlock L v g i n 0 := (cos_characteristic hL hv hg i 0).summable
  have hd := hasDerivAt_tsum (g := cosineBlock L v g i) (g' := sineBlock L v g i)
    (majorant_summable L hv hg) (cosine_deriv L v g i) (sine_bound hL hv hg i) h0 φ
  apply (hd.const_mul (Z L v g)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change _ = Z L v g * ∑' n, cosineBlock L v g i n t
    unfold cosineBlock
    rw [(cos_characteristic hL hv hg i t).tsum_eq, mul_div_cancel₀ _ (Z_pos L hv hg).ne']

theorem free_deriv (hL : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (φ : ℝ)
    (hφ : (twistZ L v g i φ).re ≠ 0) :
    HasDerivAt (free L v g i)
      (-(Z L v g * sineSeries L v g i φ / (twistZ L v g i φ).re) / v) φ :=
  ((Z_deriv hL hv hg i φ).log hφ).neg.div_const _

/-- The second derivative exists in the ordinary two-sided sense. -/
theorem free_curvature (hL : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) :
    HasDerivAt (deriv (free L v g i)) (total v g i L / v) 0 := by
  have hz : (twistZ L v g i 0).re ≠ 0 := by
    rw [Z_zero_twist hL hv hg]
    exact (Z_pos L hv hg).ne'
  have hd := Z_deriv hL hv hg i 0
  have he := (((sineSeries_deriv_zero hL hv hg i).const_mul (Z L v g)).fun_div hd hz).neg.div_const v
  have ha : deriv (free L v g i) =ᶠ[𝓝 (0 : ℝ)] fun φ =>
      -(Z L v g * sineSeries L v g i φ / (twistZ L v g i φ).re) / v := by
    filter_upwards [hd.continuousAt.eventually_ne hz] with φ hφ
    exact (free_deriv hL hv hg i φ hφ).deriv
  have h := he.congr_of_eventuallyEq ha
  rw [sine_zero, Z_zero_twist hL hv hg] at h
  convert h using 1
  have hp := Z_pos L hv hg
  field_simp
  ring


theorem twist_response (hL : 0 < L) (hv : 0 < v) (hg : 0 ≤ g) (i : Axis) :
    HasDerivAt (free L v g i) 0 0 ∧
      HasDerivAt (deriv (free L v g i)) (total v g i L/v) 0 ∧
      Y v g i L = (L:ℝ)^2 * deriv (deriv (free L v g i)) 0 / (L:ℝ)^3 := by
  have hd := free_curvature hL hv.le hg i
  refine ⟨?_,hd,?_⟩
  · have hz : (twistZ L v g i 0).re ≠ 0 := by
      rw [Z_zero_twist hL hv.le hg]
      exact (Z_pos L hv.le hg).ne'
    simpa only [sine_zero,mul_zero,zero_div,neg_zero] using free_deriv hL hv.le hg i 0 hz
  rw [Y,hd.deriv]
  field_simp

end Sweep
