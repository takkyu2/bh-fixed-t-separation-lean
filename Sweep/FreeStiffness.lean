module

public import Sweep.ModeSecond
public import Sweep.Curvature

/-! # Finite identity for the physical ideal-gas stiffness, including twist units -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem slope_physical (hL : 0 < L) (hv : 0 ≤ v) (i : Axis) (t : ℝ) :
    Z L v 0 * sineSeries L v 0 i (t*L) * (L:ℝ) =
    vacuum v L * slopeSum L v i (L^3) t := by
  have hd : HasDerivAt (fun u => (twistZ L v 0 i (u*L)).re)
      (Z L v 0 * sineSeries L v 0 i (t*L) * (L:ℝ)) t := by
    simpa only [Function.comp_def,one_mul] using
      (Z_deriv hL hv (le_refl 0) i (t*L)).comp t ((hasDerivAt_id' t).mul_const (L:ℝ))
  simp_rw [tilted_partition hL] at hd
  exact hd.unique ((coeff_deriv (U := @unitWeight L v i) (D := velocity v i t)
    (t := t) (weight_deriv v i t) (L^3)).const_mul (vacuum v L))

def responseSum (L : ℕ) (v : ℝ) (i : Axis) :=
  ∑ j ∈ range (L^3), cycleResponse L v i j * ratio (mode (L := L) v) (L^3) j

theorem response_exact (hL : 0 < L) (hv : 0 < v) (i : Axis) :
    total v 0 i L * (L:ℝ)^2 = v * responseSum L v i := by
  have : NeZero L := ⟨hL.ne'⟩
  let H := coeff (mode (L := L) v) (L^3)
  have hh : 0 < H := coeff_pos (mode_q _ _) _
  have hd := slopeSum_deriv (L := L) v i (L^3)
  have he : HasDerivAt (fun t => Z L v 0 * sineSeries L v 0 i (t*L) * (L:ℝ))
      (Z L v 0 * (-total v 0 i L * L) * L) 0 := by
    have hx : HasDerivAt (sineSeries L v 0 i) (-total v 0 i L) (0*(L:ℝ)) := by
      rw [zero_mul];exact sineSeries_deriv_zero hL hv.le (le_refl 0) i
    simpa only [Function.comp_def,one_mul] using
      (((hx.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).mul_const (L:ℝ))).const_mul
        (Z L v 0)).mul_const (L:ℝ))
  simp_rw [slope_physical hL hv.le] at he
  have hx := he.unique (hd.const_mul (vacuum v L))
  rw [Z_modes hL] at hx
  have hp := vacuum_pos v L
  have hd' : 0 < coeff (mode (L := L) v) (L^3) := hh
  simp only [responseSum,ratio,← mul_div_assoc,← sum_div]
  field_simp
  apply mul_left_cancel₀ hp.ne'
  linear_combination -hx

theorem free_stiffness (hL : 0 < L) (hv : 0 < v) (i : Axis) :
    Y v 0 i L = responseSum L v i / ((L^3:ℕ):ℝ) := by
  rw [Y,Nat.cast_pow]
  field_simp
  exact response_exact hL hv i

end Bose
end Sweep
