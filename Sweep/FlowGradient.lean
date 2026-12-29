module

public import Sweep.FlowParseval

/-! # Forward differences, divergence and the inverse Laplacian multiplier -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


def gradient (f : Site L → ℂ) (i : Axis) (x : Site L) := f (ahead x i) - f x
def divergence (F : Axis → Site L → ℂ) (x : Site L) :=
  ∑ i, (F i (Mott.behind x i) - F i x)
def stepSymbol (i : Axis) (k : Site L) := cis (angle (k i)) - 1

omit [NeZero L] in
theorem step_square (k : Site L) :
    ∑ i, ‖stepSymbol i k‖ ^ 2 = gap k := by
  simp only [stepSymbol,phase_gap,gap]

omit [NeZero L] in
theorem adjoint (f : Site L → ℂ) (F : Axis → Site L → ℂ) :
    ∑ x, f x * divergence F x = ∑ i, ∑ x, gradient f i x * F i x := by
  simp only [divergence,gradient,mul_sum,mul_sub,sub_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sub_distrib,sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (shiftSite i)]
  exact sum_congr rfl fun x _ => by
    change f (ahead x i) * F i (Mott.behind (ahead x i) i) = _
    rw [show Mott.behind (ahead x i) i = x from Mott.behind_ahead _ _]

omit [NeZero L] in
theorem divergence_symbol (F : Axis → Site L → ℂ) (k : Site L) :
    spectrum (divergence F) k = ∑ i, stepSymbol i k * spectrum (F i) k := by
  have h (x : Site L) (i : Axis) : gradient (fun y => wave y k) i x =
      stepSymbol i k * wave x k := by rw [gradient,wave_ahead,stepSymbol,sub_mul,one_mul]
  rw [spectrum,adjoint (fun y => wave y k)]
  simp only [h,spectrum,mul_sum,mul_assoc]

omit [NeZero L] in
theorem gradient_symbol (f : Site L → ℂ) (i : Axis) (k : Site L) :
    spectrum (gradient f i) k = conj (stepSymbol i k) * spectrum f k := by
  simp only [spectrum,gradient,mul_sub,sum_sub_distrib,stepSymbol,map_sub,map_one,sub_mul,one_mul]
  congr 1
  rw [mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (shiftSite i)]
  refine sum_congr rfl fun x _ => ?_
  change _ = conj (cis (angle (k i))) * (wave (ahead x i) k * f (ahead x i))
  rw [wave_ahead,← Complex.inv_eq_conj (phase_norm _),← mul_assoc,inv_mul_cancel_left₀ (cis_ne _)]

omit [NeZero L] in
theorem laplace_symbol (f : Site L → ℂ) (k : Site L) :
    spectrum (divergence (gradient f)) k = (gap k:ℂ) * spectrum f k := by
  rw [divergence_symbol,← step_square,Complex.ofReal_sum,sum_mul]
  simp only [gradient_symbol,← mul_assoc,Complex.mul_conj,Complex.sq_norm]

end Sweep.Current
