module

public import Sweep.BlurFace

/-! # Suppression of each directional derivative by cube averaging -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] [NeZero a] {x y k : Site L} {R : ℝ}


theorem box_abs (a : ℕ) [NeZero a] (k : Site L) : ‖boxSymbol a k‖ ≤ 1 := by
  have ht := NeZero.pos a
  rw [boxSymbol,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_wave]

theorem wave_face (ha : a ≤ L) (i : Axis) (k : Site L) (u : Site a) :
    ‖cis (angle (k i)) * wave (offset L u) k - wave (offset L (Sweep.ahead u i)) k‖ ≤
      2 * flag (u i = ⟨a-1,by have := NeZero.pos a; omega⟩) := by
  by_cases he : (u i).val+1 < a
  · rw [next_offset ha i u he,wave_ahead,sub_self,norm_zero]
    exact mul_nonneg zero_le_two (flag_nonneg _)
  rw [flag_one (Fin.ext (show (u i).val = a-1 by omega)),mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_wave,norm_wave,phase_norm]
  norm_num

theorem symbol_step (ha : a ≤ L) (i : Axis) (k : Site L) :
    a * (‖stepSymbol i k‖ * ‖boxSymbol a k‖) ≤ 2 := by
  let f (u : Site a) := wave (offset L u) k
  have he : stepSymbol i k * (∑ u, f u) =
      ∑ u, (cis (angle (k i)) * f u - f (Sweep.ahead u i)) := by
    rw [sum_sub_distrib,← mul_sum,stepSymbol,sub_mul,one_mul]
    exact congrArg (cis (angle (k i)) * (∑ u, f u) - ·) (Equiv.sum_comp (shiftSite i) f).symm
  have hp := NeZero.pos a
  rw [boxSymbol,norm_div,Complex.norm_natCast,← map_sum,RCLike.norm_conj,← mul_div_assoc,
    ← norm_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  change (a:ℝ)* ‖stepSymbol i k * (∑ u, f u)‖ ≤ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum
    (fun u _ => wave_face ha i k u))) (by positivity)).trans_eq ?_
  rw [← mul_sum,mul_left_comm,one_face]

end Mott.Spatial
