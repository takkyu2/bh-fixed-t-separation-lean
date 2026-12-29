module

public import Sweep.Model

/-! # Sign of the two-current trace for a positive transfer matrix -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


theorem trace_product (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ trace (A * B) := by
  let U : Matrix X X ℝ := ha.isHermitian.eigenvectorUnitary
  have e : A = U * diagonal ha.isHermitian.eigenvalues * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using!
      ha.isHermitian.spectral_theorem
  conv_rhs => arg 1; lhs; rw [e]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm U,Matrix.mul_assoc (diagonal _) _ _]
  rw [trace]
  refine sum_nonneg fun x _ => ?_
  rw [diag_apply,diagonal_mul]
  exact mul_nonneg (ha.eigenvalues_nonneg _) (hb.conjTranspose_mul_mul_same U).diag_nonneg

theorem shift_exists (ha : Aᵀ = A) : ∃ c : ℝ, (A + c • (1 : Matrix X X ℝ)).PosSemidef := by
  have h : A.IsHermitian := (conjTranspose_eq_transpose_of_trivial A).trans ha
  let U : Matrix X X ℝ := h.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => -h.eigenvalues i)).bddAbove
  have hd : PosSemidef (diagonal h.eigenvalues + c • (1 : Matrix X X ℝ)) := by
    rw [smul_one_eq_diagonal,diagonal_add]
    exact PosSemidef.diagonal fun i => by
      have := hc (Set.mem_range_self i)
      simp only [Pi.zero_apply]
      linarith
  refine ⟨c,?_⟩
  have he : A + c • (1 : Matrix X X ℝ) = φ (diagonal h.eigenvalues + c • (1 : Matrix X X ℝ)) := by
    rw [map_add,map_smul,map_one]
    exact congrArg (· + _) h.spectral_theorem
  rw [he]
  exact hd.mul_mul_conjTranspose_same U

theorem sandwich (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hj : Jᵀ = -J) (hp : Pᵀ = P) (hd : 0 < d) (he : P * P = d • P)
    (hc : Commute P A) :
    trace (P * A * J * B * J) ≤ 0 := by
  have h₁ := ha.conjTranspose_mul_mul_same P
  have h₂ := hb.conjTranspose_mul_mul_same J
  rw [conjTranspose_eq_transpose_of_trivial,hp,Matrix.mul_assoc,← hc.eq,
    ← Matrix.mul_assoc,he,smul_mul_assoc] at h₁
  rw [conjTranspose_eq_transpose_of_trivial,hj,neg_mul,neg_mul] at h₂
  have h := trace_product h₁ h₂
  rw [smul_mul_assoc,mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_smul,
    smul_eq_mul,trace_neg] at h
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_right h hd)

end Sweep.Current
