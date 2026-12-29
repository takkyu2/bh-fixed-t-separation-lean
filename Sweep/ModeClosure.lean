module

public import Sweep.ModeMatrix
public import Sweep.MarkedMode

/-! # Closing all labeled heat kernels in the plane-wave basis -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem dual_change (σ : Perm L) (x k : Config L) :
    reverseFourier L k (x ∘ σ) = reverseFourier L (k ∘ σ.symm) x := by
  change (∏ l, tensor Axis (rootDual L) (k l) (x (σ l))) =
    ∏ l, tensor Axis (rootDual L) (k (σ.symm l)) (x l)
  conv_rhs => rw [← Equiv.prod_comp σ]
  simp

theorem sew_diagonal (σ : Perm L) (k : Config L) :
    (∑ x, fourier L x k * reverseFourier L k (x ∘ σ)) =
    if ∀ l, k (σ l) = k l then (1:ℂ) else 0 := by
  have he : k ∘ σ.symm = k ↔ ∀ l, k (σ l) = k l := by
    constructor
    · intro h l
      simpa using (congrFun h (σ l)).symm
    exact fun h => funext fun l => by simpa using (h (σ.symm l)).symm
  have ht := congrArg (fun M : Matrix (Config L) (Config L) ℂ => M (k ∘ σ.symm) k)
    (inverse L)
  simp only [Matrix.mul_apply,Matrix.one_apply,he] at ht
  simpa only [mul_comm,dual_change] using ht

def unitWeight (v : ℝ) (i : Axis) (t : ℝ) (k : Site L) :=
  Real.exp (v * (dispersion i t k - 6))

def vacuum (v : ℝ) (L : ℕ) := Real.exp (6 * v * (L^3:ℕ))

theorem vacuum_pos (v : ℝ) (L : ℕ) : 0 < vacuum v L := Real.exp_pos _

theorem weight_factor (v : ℝ) (i : Axis) (t : ℝ) (k : Config L) :
    Real.exp (spectrum v i t k) = vacuum v L * ∏ l, unitWeight v i t (k l) := by
  simp only [unitWeight,vacuum,← Real.exp_sum,← Real.exp_add,spectrum,mul_sub,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1;ring

theorem diagonal_test (v : ℝ) (i : Axis) (t : ℝ) (σ : Perm L) (k : Config L) :
    (Real.exp (spectrum v i t k):ℂ) * (if ∀ l, k (σ l) = k l then (1:ℂ) else 0) =
    ((vacuum v L * joint (unitWeight v i t) σ k:ℝ):ℂ) := by
  by_cases h : ∀ l, k (σ l) = k l
  · simp [h,joint,weight_factor]
  rw [ite_eq_right h,mul_zero]
  push Not at h
  obtain ⟨l,hl⟩ := h
  rw [joint,prod_eq_zero (mem_univ l) (ite_eq_right hl),mul_zero,Complex.ofReal_zero]

theorem close_all (hL : 0 < L) (v : ℝ) (i : Axis) (t : ℝ) (σ : Perm L) :
    (∑ x, exp (generator L v i t) x (x ∘ σ)) =
    ((vacuum v L * ∑ k : Config L, joint (unitWeight v i t) σ k:ℝ):ℂ) := by
  conv_lhs => arg 2; ext x; rw [propagate hL, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,mul_sum,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← diagonal_test,← sew_diagonal,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem tilted_partition (hL : 0 < L) (v : ℝ) (i : Axis) (t : ℝ) :
    (twistZ L v 0 i (t*L)).re = vacuum v L * coeff (unitWeight v i t (L := L)) (L^3) := by
  change ((∑ σ : Perm L, ∑ x, exp (generator L v i t) x (x ∘ σ)) / ((L^3:ℕ).factorial:ℂ)).re = _
  simp only [close_all hL,← Complex.ofReal_sum,← mul_sum,
    ← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re,coeff,mul_div_assoc]

end Bose
end Sweep
