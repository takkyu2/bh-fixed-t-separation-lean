module

public import Sweep.CurrentEstimate

/-! # Exact exponential tilt of the integrated current -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


def tilted (v g : ℝ) (q : Event L → ℝ) := insertWeight v g (Real.exp ∘ q)

theorem tilted_pow (v g : ℝ) (q : Event L → ℝ) (n : ℕ) :
    weighted v g (fun w : Word L n => Real.exp (line q w)) = tilted v g q ^ n := by
  induction n with
  | zero => ext; simp [weighted,line,finalSite,weight,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ' (tilted v g q),← ih]
    ext x y
    rw [Matrix.mul_apply,tilted,marked_action v g _ x (fun z => weighted v g
      (fun w : Word L n => Real.exp (line q w)) z y)]
    simp only [weighted,of_apply]
    rw [Mott.sum_words]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    have hall : finalSite x (Fin.cons e w) = finalSite (advance x e) w := by
      simp only [finalSite,List.ofFn_cons,List.foldl_cons]
    simp only [hall,weight,List.ofFn_cons,List.foldr_cons,line_step,Real.exp_add,Function.comp_apply]
    split <;> ring

theorem tilted_sum (v g : ℝ) (q : Event L → ℝ) :
    HasSum (fun n => bill H₀ v g (fun w : Word L n => Real.exp (line q w)))
      (factor L v g * trace (joiner H₀ * exp (tilted v g q))) := by
  simp only [bill_eq,tilted_pow]
  simpa only [mul_one] using!
    (trace_series (joiner H₀) (tilted v g q) 1).mul_left (factor L v g)

theorem tilted_flip (v g : ℝ) (h : Oriented q) :
    (tilted v g q)ᵀ = tilted v g (-q) := by
  ext x y
  simp only [transpose_apply,tilted,insertWeight,of_apply,Fintype.sum_option]
  conv_lhs => rhs; rw [Fintype.sum_prod_type]
  conv_rhs => rhs; rw [Fintype.sum_prod_type]
  simp only [rate,advance,Option.elim_none,Option.elim_some,Function.comp_apply,
    Pi.neg_apply,h.1,neg_zero,ite_mul,zero_mul,← ite_and]
  congr 1
  · by_cases hxy : x=y
    · rw [hxy]
    simp [hxy,Ne.symm hxy]
  rw [← Equiv.sum_comp (Mott.reverseEdge L)]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  rw [h.2]
  exact if_congr (and_comm.trans ((flip_event x y e j).symm.trans and_comm)) rfl rfl

end Sweep.Current
