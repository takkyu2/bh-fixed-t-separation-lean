module

public import Sweep.ForwardMode
public import Mott.Character

/-! # Diagonalizing the many-body Peierls family in the noninteracting sector -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def spectrum (v : ℝ) (i : Axis) (t : ℝ) (k : Config L) :=
  ∑ l, v * dispersion i t (k l)

def generator (L : ℕ) (v : ℝ) (i : Axis) (t : ℝ) :=
  -v • twisted L 0 i (t*L)

theorem action (hL : 0 < L) (v : ℝ) (i : Axis) (t : ℝ) (x : Config L)
    (f : Config L → ℂ) :
    ∑ y, generator L v i t x y * f y =
       (v:ℂ) * ∑ l, ∑ e : Edge L, if x l = src e then
        cis (t * signStep e i) * f (Function.update x l (dst e)) else 0 := by
  have he (e : Edge L) :
      ∑ y, (hop e x y:ℂ) * f y =
      ∑ l, if x l = src e then f (Function.update x l (dst e)) else 0 :=
    Mott.move_complex _ _ x f
  rw [generator,twisted,zero_smul,zero_sub,neg_smul_neg]
  simp only [Matrix.smul_apply,Complex.real_smul,Matrix.sum_apply,Matrix.map_apply,smul_eq_mul,
    Complex.ofRealHom_eq_coe,mul_div_cancel_right₀ t (by positivity : (L:ℝ) ≠ 0),sum_mul,mul_assoc,
    ← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [← mul_sum,he,cis]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]

theorem wave_diagonal (hL : 0 < L) (v : ℝ) (i : Axis) (t : ℝ) :
    generator L v i t * fourier L =
      fourier L * diagonal (fun k => (spectrum v i t k:ℂ)) := by
  ext x k
  rw [Matrix.mul_apply,Matrix.mul_diagonal,action hL v i t x (fun y => fourier L y k)]
  simp only [edge_wave,spectrum,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun l _ => by ring

open scoped Matrix.Norms.Operator

theorem propagate (hL : 0 < L) (v : ℝ) (i : Axis) (t : ℝ) :
    exp (generator L v i t) =
      fourier L * diagonal (fun k => (Real.exp (spectrum v i t k):ℂ)) * reverseFourier L := by
  have h : SemiconjBy (fourier L) (diagonal fun k => (spectrum v i t k:ℂ))
      (generator L v i t) := (wave_diagonal hL v i t).symm
  have hd : fourier L * exp (diagonal fun k => (spectrum v i t k:ℂ)) =
      exp (generator L v i t) * fourier L := by exact h.exp_right
  have eq : exp (fun k : Config L => (spectrum v i t k:ℂ)) =
      fun k => (Real.exp (spectrum v i t k):ℂ) := by
    funext k
    rw [Pi.coe_exp,← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]
  rw [Matrix.exp_diagonal,eq] at hd
  rw [hd,Matrix.mul_assoc,orthogonal,Matrix.mul_one]

end Bose
end Sweep
