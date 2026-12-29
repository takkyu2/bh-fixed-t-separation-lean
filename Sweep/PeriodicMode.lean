module

public import Sweep.Model
public import Mott.Winding

/-! # Fourier characters with the physical period, including odd side lengths -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def angle (k : Fin L) := 2 * Real.pi * k.val / L

def cis (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
@[simp] theorem cis_ne (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _

theorem cis_sum (t u : ℝ) : cis (t+u) = cis t * cis u := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem cis_neg (t : ℝ) : cis (-t) = (cis t)⁻¹ := by
  rw [cis,cis,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

theorem cis_cos (t : ℝ) : cis t + cis (-t) = ((2 * Real.cos t:ℝ):ℂ) := by
  simp only [cis,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos]
  ring

theorem periodicity (k : Fin L) : cis (angle k * L) = 1 := by
  have hl : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  rw [angle,div_mul_cancel₀ _ hl,cis]
  convert Complex.exp_int_mul_two_pi_mul_I k.val using 2
  push_cast
  ring

theorem cis_rotate (k x : Fin L) :
    cis (angle k * (finRotate L x).val) = cis (angle k * x.val) * cis (angle k) := by
  have hx := Mott.rotate_lift x
  have hu : ((finRotate L x).val:ℝ) + (if x.val+1=L then (L:ℝ) else 0) =
      (x.val:ℝ)+1 := by
    split_ifs at * <;> norm_cast <;> omega
  have ha : cis (angle k * (if x.val+1=L then (L:ℝ) else 0)) = 1 := by
    split
    · exact periodicity k
    simp
  conv_lhs => rw [← mul_one (cis _),← ha,← cis_sum,← mul_add,hu,mul_add,mul_one,cis_sum]

theorem angle_inj {k l : Fin L} (h : cis (angle k) = cis (angle l)) : k = l := by
  obtain ⟨z,hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have he : angle k = angle l + (z:ℝ) * (2 * Real.pi) := by
    simpa using congrArg Complex.im hz
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (Fin.pos k)
  have hx : (k.val:ℝ) = (l.val:ℝ) + z * (L:ℝ) := by
    unfold angle at he
    field_simp at he
    simpa only [mul_comm (L:ℝ)] using he
  have ht : (k.val:ℤ) = l.val + z * L := by exact_mod_cast hx
  have hp := k.isLt
  have hq := l.isLt
  apply Fin.ext
  rcases lt_trichotomy z 0 with h|h|h
  · have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) (by positivity : (0:ℤ) ≤ L)
    omega
  · simp [h] at ht;omega
  have := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (by positivity : (0:ℤ) ≤ L)
  omega

end Bose
end Sweep
