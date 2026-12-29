module

public import Sweep.ModeClosure
public import Sweep.GroundCost

/-! # The zero-field momentum measure for the physical symmetrized trace -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def gap (k : Site L) := ∑ j, 2 * (1-Real.cos (angle (k j)))

def mode (v : ℝ) (k : Site L) := Real.exp (-v * gap k)

theorem gap_nn (k : Site L) : 0 ≤ gap k :=
  sum_nonneg fun _ _ => mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _))

theorem mode_none [NeZero L] (v : ℝ) : mode v (0 : Site L) = 1 := by
  simp [mode,gap,angle]

theorem mode_q (L : ℕ) [NeZero L] (v : ℝ) (j : ℕ) :
    0 ≤ q (mode (L := L) v) j :=
  q_nn (w := mode (L := L) v) (fun _ => (Real.exp_pos _).le) ⟨0,mode_none v⟩ j

theorem weight_zero (v : ℝ) (i : Axis) :
    unitWeight (L := L) v i 0 = mode v := by
  funext k
  simp only [unitWeight,dispersion,localAngle,ite_self,add_zero,mode,gap,mul_sub,
    sum_sub_distrib,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  congr 1
  ring

theorem as_complex [DecidableEq X] (A : Matrix X X ℝ) (x y : X) :
    exp (A.map Complex.ofRealHom) x y = (exp A x y:ℂ) := by
  rw [← (Mott.matrix_series_entry _ _ _).tsum_eq,← (Mott.matrix_series_entry A x y).tsum_eq,
    Complex.ofReal_tsum]
  exact tsum_congr fun j => by
    rw [← Matrix.map_pow]
    simp [Complex.real_smul]

theorem zero_matrix (L : ℕ) (v : ℝ) (i : Axis) :
    generator L v i 0 = (-v • H L 0).map Complex.ofRealHom := by
  ext x y
  simp [generator,twisted,H,Matrix.smul_apply,Matrix.sum_apply,Complex.real_smul]

theorem seam_modes (hL : 0 < L) (v : ℝ) (σ : Perm L) :
    seam v 0 σ = vacuum v L * ∑ k : Config L, joint (mode v) σ k := by
  apply Complex.ofReal_injective
  have ht := close_all hL v 0 0 σ
  rw [weight_zero,zero_matrix] at ht
  simpa only [as_complex,seam,Complex.ofReal_sum] using ht

theorem Z_modes (hL : 0 < L) (v : ℝ) :
    Z L v 0 = vacuum v L * coeff (mode (L := L) v) (L^3) := by
  simp only [Z,seam_modes hL,← mul_sum,coeff,mul_div_assoc]

theorem law_modes (hL : 0 < L) (v : ℝ) (σ : Perm L) :
    law v 0 σ = (∑ k : Config L, joint (mode v) σ k) /
      (L^3).factorial / coeff (mode (L := L) v) (L^3) := by
  rw [law,Z_modes hL,seam_modes hL,div_div, mul_left_comm (↑(L^3).factorial:ℝ),
    mul_div_mul_left _ _ (vacuum_pos _ _).ne']

end Bose
end Sweep
