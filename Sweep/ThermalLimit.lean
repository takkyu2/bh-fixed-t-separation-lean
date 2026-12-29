module

public import Sweep.ExcitedLimit

/-! # Summation in the canonical volume and concentration scale -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem above_volume (j : ℕ) : ∀ᶠ L : ℕ in atTop, j < L^3 :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually (eventually_gt_atTop j)

theorem growing_sum (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, Tendsto (fun L => f L j) atTop (𝓝 (a j)))
    (hb : ∀ L, 0 < L → ∀ j < L^3, |f L j| ≤ c*sieve j) :
    Tendsto (fun L => ∑ j ∈ range (L^3), f L j) atTop (𝓝 (∑' j, a j)) := by
  let F := fun L j => if j < L^3 then f L j else 0
  have hh (j : ℕ) : Tendsto (fun L => F L j) atTop (𝓝 (a j)) := by
    apply (h j).congr'
    filter_upwards [above_volume j] with L hl
    simp [F,hl]
  have he (L : ℕ) : ∑' j, F L j = ∑ j ∈ range (L^3), f L j := by
    rw [tsum_eq_sum (s := range (L^3)) (fun j hj => ite_eq_right (mt mem_range.mpr hj))]
    exact sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  simp_rw [← he]
  apply tendsto_tsum_of_dominated_convergence (sieve_sum.mul_left c) hh
  filter_upwards [eventually_gt_atTop 0] with L hl
  intro j
  rw [Real.norm_eq_abs]
  unfold F
  split
  · exact hb L hl j ‹_›
  rw [abs_zero]
  exact mul_nonneg hc (sieve_pos _).le

theorem thermal_average (hv : 1 ≤ v) :
    Tendsto (fun L => meanCount (mode (L := L) v) (L^3) / ((L^3:ℕ):ℝ))
      atTop (𝓝 (∑' j, idealTerm v j)) := by
  simp only [meanCount,sum_div]
  apply growing_sum _ _ (by positivity : 0 ≤ 1000/v) (q_limit v)
  intro L hl j _
  have : NeZero L := ⟨hl.ne'⟩
  rw [abs_of_nonneg (div_nonneg (mode_q _ _ _) (by positivity))]
  exact norm_q hl hv j

theorem thermal_variance (hv : 1 ≤ v) :
    Tendsto (fun L => spreadCount (mode (L := L) v) (L^3) / ((L^3:ℕ):ℝ)^2)
      atTop (𝓝 0) := by
  let f := fun L j => q (mode (L := L) v) j / ((L^3:ℕ):ℝ) *
    (((j+1:ℕ):ℝ)/((L^3:ℕ):ℝ))
  have h (j : ℕ) : Tendsto (fun L => f L j) atTop (𝓝 0) := by
    simpa only [f,mul_zero] using (q_limit v j).mul
      (tendsto_const_nhds (x := ((j+1:ℕ):ℝ)) |>.div_atTop volume_top)
  have hb (L : ℕ) (hl : 0 < L) (j : ℕ) (hj : j < L^3) :
      |f L j| ≤ (1000/v)*sieve j := by
    have : NeZero L := ⟨hl.ne'⟩
    have hp := div_nonneg (mode_q L v j) (by positivity : 0 ≤ ((L^3:ℕ):ℝ))
    unfold f
    rw [abs_of_nonneg (mul_nonneg hp (by positivity))]
    exact (mul_le_of_le_one_right hp ((div_le_one (by positivity)).mpr
      (Nat.cast_le.mpr hj))).trans (norm_q hl hv _)
  simpa only [spreadCount,sum_div,f,div_mul_div_comm,sq,tsum_zero] using
    growing_sum f (fun _ => 0) (by positivity : 0 ≤ 1000/v) h hb

theorem ideal_bound (hv : 2^45 ≤ v) : 31/32 ≤ idealMass v := by
  have he : ∑' j, idealTerm v j ≤ 1/32 := by
    apply le_of_tendsto (thermal_average (cool hv))
    filter_upwards [eventually_gt_atTop 0] with L hl
    exact fraction_small hl hv
  unfold idealMass
  linarith only [he]


end Bose
end Sweep
