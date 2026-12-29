module

public import Sweep.TraceSlice

/-! # Projected Golden–Thompson inequality and removal of the skew part -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


variable (hp : Pᵀ = P) (hd : 0 < d) (he : P * P = d • P)

def selfAdj (A : Matrix X X ℝ) := (1/2:ℝ) • A + (1/2:ℝ) • Aᵀ

omit [Fintype X] [DecidableEq X] in
theorem selfAdj_sym (A : Matrix X X ℝ) : (selfAdj A)ᵀ = selfAdj A := by
  rw [selfAdj,transpose_add,transpose_smul,transpose_smul,transpose_transpose,add_comm]

include hp hd he

theorem product_bound (ha : Aᵀ = A) (hb : Bᵀ = B)
    (ca : Commute P A) (cb : Commute P B) (k : ℕ) :
    trace (P * (flow A (dt k) * flow B (dt k))^(2^k)) ≤ trace (P * (exp A * exp B)) := by
  induction k with
  | zero => simp [flow,dt]
  | succ k ih =>
    have h := (doubling hp hd he k).1 _ ((flow_comm ca (dt (k+1))).mul_right
      (flow_comm cb (dt (k+1))))
    rw [sym_square (by rw [flow_sym,ha]) (by rw [flow_sym,hb]) (flow_comm ca _),
      twice_flow,twice_flow,dt_succ] at h
    exact h.trans ih

theorem golden [Nonempty X] (ha : Aᵀ = A) (hb : Bᵀ = B)
    (ca : Commute P A) (cb : Commute P B) :
    trace (P * exp (A+B)) ≤ trace (P * (exp A * exp B)) :=
  le_of_tendsto (product_trace P A B) (Eventually.of_forall (product_bound hp hd he ha hb ca cb))

theorem sym_bound [Nonempty X] (hc : Commute P A) :
    trace (P * exp A) ≤ trace (P * exp (selfAdj A)) := by
  refine ge_of_tendsto (product_trace P ((1/2:ℝ) • A) ((1/2:ℝ) • Aᵀ)) ?_
  refine Eventually.of_forall fun k => ?_
  have h := (doubling hp hd he k).1 _ (flow_comm hc (dt (k+1)))
  have hu : dt k * (1/2) = dt (k+1) := by linarith only [dt_succ k]
  rw [show dt (k+1) = 1/((2^(k+1):ℕ):ℝ) from rfl,full_flow _ _ (by positivity),
    flow_sym] at h
  simp only [flow,smul_smul,hu]
  exact h

end Sweep.Current
