module

public import Sweep.ModeDerivative

/-! # Odd first moment and curvature of a fixed-length cycle -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def modeSlope (L : ℕ) (v : ℝ) (i : Axis) (t : ℝ) (j : ℕ) :=
  ∑ k : Site L, unitWeight v i t k^(j+1) * velocity v i t k

def currentMode (v : ℝ) (i : Axis) (j : ℕ) (k : Site L) :=
  mode v k^(j+1) * (2 * Real.cos (angle (k i)) -
    4 * ((j:ℝ)+1) * v * Real.sin (angle (k i))^2)

def cycleResponse (L : ℕ) (v : ℝ) (i : Axis) (j : ℕ) :=
  ∑ k : Site L, currentMode v i j k

variable [NeZero L]

theorem angle_minus (x : Fin L) :
    Real.cos (angle (-x)) = Real.cos (angle x) ∧
    Real.sin (angle (-x)) = -Real.sin (angle x) := by
  by_cases h : x = 0
  · simp [h,angle]
  have he : angle (-x) = 2*Real.pi - angle x := by
    rw [angle,Fin.val_neg,ite_eq_right h,Nat.cast_sub x.isLt.le,angle]
    have hh : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    field_simp
  rw [he,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
  trivial

theorem slope_zero (v : ℝ) (i : Axis) (j : ℕ) : modeSlope L v i 0 j = 0 := by
  have he : modeSlope L v i 0 j = -modeSlope L v i 0 j := by
    rw [modeSlope]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (Site L))]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [weight_zero,Equiv.neg_apply,mode,gap,Pi.neg_apply,velocity,add_zero,
      (angle_minus _).1,(angle_minus _).2]
    ring
  exact eq_zero_of_neg_eq he.symm

omit [NeZero L] in
theorem velocity_deriv (v : ℝ) (i : Axis) (k : Site L) :
    HasDerivAt (fun u => velocity v i u k) (-2*v*Real.cos (angle (k i))) 0 := by
  simpa only [add_zero,mul_one,velocity] using
    (((hasDerivAt_id' (0:ℝ)).const_add (angle (k i))).sin.const_mul (-2*v))

omit [NeZero L] in
theorem slope_deriv (L : ℕ) (v : ℝ) (i : Axis) (j : ℕ) :
    HasDerivAt (fun u => modeSlope L v i u j) (-v * cycleResponse L v i j) 0 := by
  rw [cycleResponse,mul_sum]
  unfold modeSlope
  apply HasDerivAt.fun_sum
  intro k _
  convert ((weight_deriv v i 0 k).pow (j+1)).mul (velocity_deriv v i k) using 1
  simp only [weight_zero,Pi.pow_apply,currentMode,velocity,add_zero,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    pow_succ]
  ring

def slopeSum (L : ℕ) (v : ℝ) (i : Axis) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ range n, modeSlope L v i t j * coeff (unitWeight (L := L) v i t) (n-(j+1))

theorem slopeSum_deriv (v : ℝ) (i : Axis) (n : ℕ) :
    HasDerivAt (slopeSum L v i n)
      (-v * ∑ j ∈ range n, cycleResponse L v i j * coeff (mode (L := L) v) (n-(j+1))) 0 := by
  rw [mul_sum]
  unfold slopeSum
  apply HasDerivAt.fun_sum
  intro j _
  have ht := (slope_deriv L v i j).mul
    (coeff_deriv (U := @unitWeight L v i) (D := velocity v i 0) (t := 0)
      (weight_deriv v i 0) (n-(j+1)))
  simpa only [slope_zero,weight_zero,zero_mul,add_zero,mul_assoc] using! ht

end Bose
end Sweep
