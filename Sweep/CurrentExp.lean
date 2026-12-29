module

public import Sweep.CurrentTerms

/-! # Antisymmetric insertions in a projected exponential with a general symmetric generator -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


theorem corner_series (P : Matrix X X ℝ) (T : Trio X) (i : Fin 3) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ * trace (P * corner i (T ^ n)))
      (trace (P * corner i (exp T))) := by
  simp only [trace,diag_apply,Matrix.mul_apply,corner,of_apply,mul_sum]
  refine hasSum_sum fun x _ => hasSum_sum fun y _ => ?_
  simp_rw [mul_left_comm _ (P x y)]
  exact (Mott.matrix_series_entry T (i,y) (2,x)).mul_left (P x y)

theorem exp_sign (ha : Aᵀ = A) (hj : Jᵀ = -J) (hp : Pᵀ = P)
    (hd : 0 < d) (he : P * P = d • P) (hc : Commute P A) :
    trace (P * corner 0 (exp (triple A J))) ≤ 0 := by
  obtain ⟨c,hh⟩ := shift_exists ha
  have ht := hc.add_right ((Commute.one_right P).smul_right c)
  have ht' := expansion_sign hh hj hp hd he ht
  have h : trace (P * corner 0 (exp (triple (A + c • (1 : Matrix X X ℝ)) J))) ≤ 0 := by
    rw [← (corner_series ..).tsum_eq]
    exact tsum_nonpos fun n => mul_nonpos_of_nonneg_of_nonpos (by positivity) (ht' n)
  have hs : ∀ T : Trio X, corner 0 (Real.exp c • T) = Real.exp c • corner 0 T := fun _ => rfl
  rw [triple_shift,Mott.exp_shift,hs,Matrix.mul_smul,trace_smul,smul_eq_mul] at h
  exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)

end Sweep.Current
