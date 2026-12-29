module

public import Mott.MeshLaw

/-! # Second moment of the starting occupation without an occupancy cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p J : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}

namespace MeshLaw
variable (P : MeshLaw p J B h t)
include P

theorem energy_mean :
    P.law.eval (fun q => diagonalEnergy h q.1) ≤ 16*p := by
  let D : LabelKernel S p := Matrix.of fun x _ => (t/2)*diagonalEnergy h (occupation x)
  have hd : Anonymous D := by
    intro x y τ
    simp [D,occupation_comp]
  have ht : 0 < t := P.positive
  have hv : 1 ≤ t * (J:ℝ) := P.span
  have hj : 0 < J := Nat.pos_of_ne_zero fun he => by norm_num [he] at hv
  have hr' (x : S) : ∑ y, ((2:ℝ) • B) x y ≤ 12 := by
    simp only [Matrix.smul_apply,smul_eq_mul,← mul_sum]
    linarith [P.rows x]
  have hb' (x y : S) : 0 ≤ ((2:ℝ) • B) x y := mul_nonneg zero_le_two (P.rate x y)
  have hf := slot_floor P.filling P.rate ht.le h J
  have hc := slot_cap P.filling P.offset hb' (half_pos ht).le hr' J
  have he (x y) :
      slice p h B t x y * Real.exp (D x y) = slice p h ((2:ℝ) • B) (t/2) x y := by
    rw [slice_apply,slice_apply,mul_right_comm,← Real.exp_add]
    congr 1
    · congr 1
      rw [show D x y = t/2 * diagonalEnergy h (occupation x) from rfl]
      ring
    simp only [parallelStep,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    exact prod_congr rfl fun i _ => by ring
  have ha := tally_bound (slice_nonneg h P.rate ht.le) (slice_anonymous _ _ _ _)
    (slice_anonymous _ _ _ _) hd he (show 1 ≤ J from hj) hj (zero_lt_one.trans_le hf)
    (hc.trans (le_mul_of_one_le_right (Real.exp_pos _).le hf))
  have hs (z : Strip S p 1) : Steps.tally D z = t/2 * diagonalEnergy h z.1.1 := by
    simp [Steps.tally,Steps.read,D]
  change (P.strip 1).eval (Steps.tally D) ≤ _ at ha
  rw [← P.strip_eval (T := 1) hj]
  rw [show Steps.tally D = fun z : Strip S p 1 => t/2*diagonalEnergy h z.1.1 from funext hs,
    Weighted.eval_mul,Nat.cast_one,one_mul,le_div_iff₀ (by positivity : 0 < (J:ℝ))] at ha
  apply le_of_mul_le_mul_left _ (show 0 < t*(J:ℝ) from by positivity)
  linarith only [ha,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) p)]

theorem square_load :
    P.law.eval (fun q => ∑ x, (number q.1 x:ℝ)^2) ≤ 33*p := by
  have he (u : Occ S p) : ∑ x, (number u x:ℝ)^2 = 2*diagonalEnergy h u + p := by
    rw [diagonalEnergy_eq,← P.filling,sub_self,mul_zero,sub_zero,potential,mul_sum]
    conv_rhs => rhs; rw [← number_sum u,Nat.cast_sum]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he,Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ P.total]
  linarith only [P.energy_mean]

end MeshLaw
end Mott

