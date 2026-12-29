module

public import Sweep.TraceGolden

/-! # Loewner comparison of projected exponential traces -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


variable (hp : Pᵀ = P) (hd : 0 < d) (he : P * P = d • P)

theorem exp_contraction (ha : A.PosSemidef) : PosSemidef (1 - exp (-A)) := by
  let U : Matrix X X ℝ := ha.isHermitian.eigenvectorUnitary
  let u := ha.isHermitian.eigenvalues
  have h₁ : Uᴴ * U = 1 := Unitary.coe_star_mul_self ha.isHermitian.eigenvectorUnitary
  have h₂ : U * Uᴴ = 1 := Unitary.coe_mul_star_self ha.isHermitian.eigenvectorUnitary
  have h : A = U * diagonal u * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using!
      ha.isHermitian.spectral_theorem
  have hu : -A * U = U * -diagonal u := by
    rw [neg_mul,mul_neg,h,Matrix.mul_assoc,h₁,mul_one]
  have hm : PosSemidef (1 - exp (-diagonal u)) := by
    rw [diagonal_neg,Matrix.exp_diagonal,← diagonal_one,diagonal_sub]
    refine PosSemidef.diagonal fun i => ?_
    simp only [Pi.coe_exp,Pi.zero_apply,← Real.exp_eq_exp_ℝ]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha.eigenvalues_nonneg i)))
  have hh := hm.mul_mul_conjTranspose_same U
  rwa [mul_sub,mul_one,← Mott.exp_intertwine hu,sub_mul,Matrix.mul_assoc,h₂,mul_one] at hh

theorem exp_positive (ha : Aᵀ = A) : (exp A).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (flow A (1/2))
  rw [conjTranspose_eq_transpose_of_trivial,flow_sym,ha,← sq,twice_flow,flow] at h
  norm_num at h
  exact h

include hp hd he

theorem exp_test (ha : Aᵀ = A) (hc : Commute P A) (hb : B.PosSemidef) :
    0 ≤ trace (P * exp A * B) := by
  have h := (exp_positive ha).conjTranspose_mul_mul_same P
  rw [conjTranspose_eq_transpose_of_trivial,hp,Matrix.mul_assoc,
    Mott.exp_intertwine hc.eq.symm,← Matrix.mul_assoc,he,smul_mul_assoc] at h
  have hh := trace_product h hb
  rw [smul_mul_assoc,trace_smul,smul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh hd

theorem exp_order [Nonempty X] (ha : Aᵀ = A) (ca : Commute P A) (cb : Commute P B)
    (hm : (A-B).PosSemidef) : trace (P * exp B) ≤ trace (P * exp A) := by
  have hs : (-(A-B))ᵀ = -(A-B) := by
    rw [transpose_neg,← conjTranspose_eq_transpose_of_trivial,hm.isHermitian.eq]
  have h := golden hp hd he ha hs ca (ca.sub_right cb).neg_right
  rw [neg_sub,add_sub_cancel,← Matrix.mul_assoc] at h
  have hh := exp_test hp hd he ha ca (exp_contraction hm)
  rw [mul_sub,mul_one,trace_sub] at hh
  rw [neg_sub] at hh
  exact h.trans (sub_nonneg.mp hh)

end Sweep.Current
