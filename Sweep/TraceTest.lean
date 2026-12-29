module

public import Sweep.TraceRows

/-! # Trace estimate from a symmetric nonnegative increment over an unperturbed walk -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


variable (hp : Pᵀ = P) (hd : 0 < d) (he : P * P = d • P)

include hp hd he

theorem trace_test [Nonempty X] (ha : Aᵀ = A) (ca : Commute P A) (cb : Commute P B)
    (hb : ∀ x y, 0 ≤ (selfAdj B - A) x y)
    (hc : Commute P (diagonal (rows (selfAdj B - A)))) :
    trace (P * exp B) ≤
      ∑ x, (P * exp A) x x * Real.exp (rows (selfAdj B - A) x) := by
  have h := row_order (A := selfAdj B - A) (by rw [transpose_sub,selfAdj_sym,ha]) hb
  have hm : PosSemidef (A + diagonal (rows (selfAdj B - A)) - selfAdj B) := by
    rw [show A + diagonal (rows (selfAdj B - A)) - selfAdj B =
      diagonal (rows (selfAdj B - A)) - (selfAdj B - A) by abel]
    exact h
  have hu : Commute P (selfAdj B) :=
    (cb.smul_right _).add_right ((commute_flip hp cb).smul_right _)
  refine (sym_bound hp hd he cb).trans
    ((exp_order hp hd he (by rw [transpose_add,ha]; simp) (ca.add_right hc) hu hm).trans ?_)
  refine (golden hp hd he ha (by simp) ca hc).trans_eq ?_
  rw [Matrix.exp_diagonal,← Matrix.mul_assoc,trace]
  simp only [diag_apply,mul_diagonal,Pi.coe_exp,← Real.exp_eq_exp_ℝ]

end Sweep.Current
