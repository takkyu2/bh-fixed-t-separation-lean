module

public import Sweep.BalanceEstimates

/-! # Absorbing the polynomial losses after fixing the physical parameters -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d : ℝ}

theorem half_decay (k : ℕ) :
    Tendsto (fun L : ℕ => (L:ℝ)^k * Real.exp (-(L:ℝ)/2)) atTop (𝓝 0) := by
  have hd : Tendsto (fun L : ℕ => (L:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hd).const_mul ((2:ℝ)^k)
  rw [mul_zero] at ht
  refine ht.congr fun L => ?_
  simp only [Function.comp_apply,neg_div,← mul_assoc,← mul_pow]
  ring_nf

def overhead (d A : ℝ) (L : ℕ) :=
  cap d L * (A * Real.exp (-(L:ℝ))) +
  (cap d L + (L:ℝ)^3) * (2 * Real.exp (-(L:ℝ)) * ((L:ℝ)^3 * (L^3 + 1)))

theorem overhead_small (d A : ℝ) :
    ∀ᶠ L : ℕ in atTop, overhead d A L ≤ Real.exp (-(L:ℝ)/2) := by
  have ht := ((((half_decay 4).const_mul (d^2*A)).add
    ((half_decay 10).const_mul (2*d^2))).add ((half_decay 7).const_mul (2*d^2))).add
      (((half_decay 9).const_mul 2).add ((half_decay 6).const_mul 2))
  simp only [mul_zero,add_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with L hL
  have he : Real.exp (-(L:ℝ)) = Real.exp (-(L:ℝ)/2) * Real.exp (-(L:ℝ)/2) := by
    rw [← Real.exp_add,add_halves]
  have hh := mul_le_mul_of_nonneg_right (Set.mem_Iic.mp hL) (Real.exp_pos (-(L:ℝ)/2)).le
  rw [one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [overhead,cap,he]
  ring

theorem always_small (hv : 0 < v) (hg : 0 ≤ g) :
    ∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ shortI v g (price v g) i L ∧
      shortI v g (price v g) i L ≤ Real.exp (-(L:ℝ)/2) ∧
      I v g i L ≤ cap (price v g) L + Real.exp (-(L:ℝ)/2) := by
  filter_upwards [overhead_small (price v g) 0, eventually_gt_atTop 0] with L hL hl
  have hh : (L:ℝ)^3 * payment v g L ≤ Real.exp (-(L:ℝ)/2) := by
    refine le_trans ?_ hL
    rw [overhead,zero_mul,mul_zero,zero_add]
    refine le_trans (mul_le_mul_of_nonneg_left (payment_le L hv.le hg) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  intro i
  obtain ⟨h₁,h₂⟩ := tail_turn hl hv hg i
  exact ⟨h₁,h₂.trans hh,(loose_upper hl hv hg i).trans (add_le_add_right hh _)⟩

theorem loss_le {A : ℝ} (hl : 0 < L) (hv : 0 < v) (hg : 0 ≤ g) (i : Axis)
    (ht : total v g i L ≤ A * Real.exp (-(L:ℝ))) :
    I v g i L - retained v g (price v g) i L ≤ overhead (price v g) A L := by
  rw [sub_le_iff_le_add',overhead,← add_assoc]
  refine (retained_lower hl hv hg i).trans (add_le_add (add_le_add_right ?_ _) ?_)
  · exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (payment_le _ hv.le hg)
    (add_nonneg (sq_nonneg _) (by positivity))

end Kernel
end Sweep
