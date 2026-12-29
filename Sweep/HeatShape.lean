module

public import Sweep.FreeStiffness

/-! # One-dimensional periodic heat kernel, pointwise Gaussian and exponential bounds -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def bandEnergy (x : ℝ) := 2 * (1 - Real.cos x)
def heatLine (t x : ℝ) := Real.exp (-t * bandEnergy x)

theorem band_nonneg (x : ℝ) : 0 ≤ bandEnergy x :=
  mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _))

theorem heat_bounds {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 < heatLine t x ∧ heatLine t x ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht) (band_nonneg _))⟩

theorem heat_half {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1/2) :
    u^2 ≤ bandEnergy (2 * Real.pi * u) := by
  have hp := Real.pi_pos
  have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi*u)
    (by nlinarith only [hh,hp])
  rw [div_mul_eq_mul_div,mul_left_comm,mul_div_cancel_left₀ _ hp.ne'] at h
  rw [bandEnergy,mul_assoc,Real.cos_two_mul]
  have hs := Real.sin_sq_add_cos_sq (Real.pi*u)
  nlinarith only [hs,hu,h]

def radius (x : Fin L) := min x.val (L - x.val)

theorem angle_lower (x : Fin L) :
    ((radius x : ℝ) / L)^2 ≤ bandEnergy (angle x) := by
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (Fin.pos x)
  have hx : (radius x:ℝ)/L ≤ 1/2 := by
    rw [div_le_iff₀ hl]
    have he : (2:ℝ) * radius x ≤ L := by exact_mod_cast (show 2 * radius x ≤ L by
      unfold radius; omega)
    linarith only [he]
  have h := heat_half (by positivity) hx
  rw [← mul_div_assoc] at h
  rcases le_total x.val (L - x.val) with ht|ht
  · rw [radius,min_eq_left ht] at h ⊢
    exact h
  rw [radius,min_eq_right ht,Nat.cast_sub x.isLt.le,
    show 2 * Real.pi * ((L:ℝ)-x.val)/L = 2 * Real.pi - angle x by
      unfold angle;field_simp,bandEnergy,Real.cos_two_pi_sub] at h
  rw [radius,min_eq_right ht,Nat.cast_sub x.isLt.le]
  exact h

theorem linear_heat {t : ℝ} (ht : 0 ≤ t) (x : Fin L) :
    heatLine t (angle x) ≤ 3 * Real.exp (-(Real.sqrt t / L) * radius x) := by
  have hx := mul_le_mul_of_nonneg_left (angle_lower x) ht
  let z := Real.sqrt t / L * radius x
  have hz : z^2 = t * ((radius x:ℝ)/L)^2 := by
    unfold z
    rw [mul_pow,div_pow,Real.sq_sqrt ht]
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le)
  rw [heatLine,← Real.exp_add,Real.exp_le_exp,neg_mul,neg_mul]
  change -(t*bandEnergy (angle x)) ≤ 1 + -z
  nlinarith only [hx,hz,sq_nonneg (z-1/2)]

end Bose
end Sweep
