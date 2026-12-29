module

public import Sweep.LegActivity
public import Sweep.LegLift

/-! # Exponential mean-square error from reconstructing one-period displacements -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {b c C : ℝ} {i k : Label L} {σ τ : Perm L}

variable {R : ℝ} {h : History L n}

def shortLeg (R : ℝ) (d : Axis) (x : Config L) (f : Perm L) (j : Label L) :=
  localStep R d (x j) (x (f j))

def remainder (R : ℝ) (d : Axis) (h : History L n) (j : Label L) :=
  leg h.2.2 d j - shortLeg R d h.2.1 h.1 j

theorem remainder_le (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : mass v g h ≠ 0)
    (hR : 0 ≤ R) (hL : 2 * R < L) (d : Axis) (j : Label L) :
    (remainder R d h j)^2 ≤ 4 * Real.exp (-R) * Real.exp (3 * activity {j} h.2.2) := by
  unfold remainder shortLeg
  by_cases he : activity {j} h.2.2 ≤ R
  · rw [leg_resolve hv hg hh d j hL he,sub_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  let m := activity {j} h.2.2
  have hm : R < m := not_le.mp he
  rw [← sq_abs,mul_assoc,← Real.exp_add]
  refine le_trans (b := (2 * Real.exp m)^2) (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans ?_) _) ?_
  · exact (add_le_add (leg_le _ _ _) (local_le hR _ _ _)).trans
      (by linarith only [Real.add_one_le_exp m,hm])
  rw [mul_pow,← Real.exp_nat_mul]
  norm_num
  change R + 2 * m ≤ 3*m
  linarith

theorem remainder_sum (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : mass v g h ≠ 0)
    (hR : 0 ≤ R) (hL : 2 * R < L) (d : Axis) :
    (∑ j, |remainder R d h j|)^2 ≤
      ((L^3:ℕ) : ℝ) * (4 * Real.exp (-R) * legBill h) := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ : Label L => (1:ℝ))
    (fun j => |remainder R d h j|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs,card_univ,
    Fintype.card_fin] at he
  rw [legBill,mul_sum]
  exact he.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    remainder_le hv hg hh hR hL d j) (by positivity))

end Kernel
end Sweep
