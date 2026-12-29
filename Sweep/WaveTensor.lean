module

public import Sweep.PeriodicMode

/-! # Tensor Fourier inversion on every point of every particle configuration -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def rootWave (L : ℕ) : Matrix (Fin L) (Fin L) ℂ :=
  .of fun x k => cis (angle k * x.val)

def rootDual (L : ℕ) : Matrix (Fin L) (Fin L) ℂ :=
  .of fun k x => (rootWave L x k)⁻¹ / L

theorem root_orthogonal (k t : Fin L) :
    ∑ x, (rootWave L x k)⁻¹ * rootWave L x t = if k = t then (L:ℂ) else (0:ℂ) := by
  by_cases h : k = t
  · subst t; simp [rootWave]
  rw [ite_eq_right h]
  let S := ∑ x, (rootWave L x k)⁻¹ * rootWave L x t
  have hh : cis (angle k) * S = cis (angle t) * S := by
    unfold S
    conv_lhs => rw [← Equiv.sum_comp (finRotate L)]
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [rootWave,of_apply,cis_rotate]
    field_simp
  exact (mul_eq_mul_right_iff.mp hh).resolve_left (fun he => h (angle_inj he))

theorem root_inverse (L : ℕ) : rootDual L * rootWave L = 1 := by
  ext k t
  have hl : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [rootDual,of_apply,div_mul_eq_mul_div,← sum_div,root_orthogonal]
  split <;> simp [hl]

def tensor (X : Type) [Fintype X] {Y : Type} (F : Matrix Y Y ℂ) :
    Matrix (X → Y) (X → Y) ℂ := .of fun x y => ∏ i, F (x i) (y i)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
theorem tensor_mul (X : Type) [Fintype X] [DecidableEq X] (F G : Matrix Y Y ℂ) :
    tensor X F * tensor X G = tensor X (F * G) := by
  ext x y
  simp only [Matrix.mul_apply,tensor,of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum fun i j => F (x i) j * G j (y i)).symm

omit [Fintype Y] in
theorem tensor_one (X : Type) [Fintype X] [DecidableEq X] :
    tensor X (1 : Matrix Y Y ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [tensor,Matrix.one_apply]
  rw [Matrix.one_apply,ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

def fourier (L : ℕ) := tensor (Label L) (tensor Axis (rootWave L))
def reverseFourier (L : ℕ) := tensor (Label L) (tensor Axis (rootDual L))

theorem inverse (L : ℕ) : reverseFourier L * fourier L = 1 := by
  rw [reverseFourier,fourier,tensor_mul,tensor_mul,root_inverse,tensor_one,tensor_one]

theorem orthogonal (L : ℕ) : fourier L * reverseFourier L = 1 :=
  mul_eq_one_comm.mp (inverse L)

end Bose
end Sweep
