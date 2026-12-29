module

public import Sweep.SoftLaw

/-! # Joint averaging preserves the full corrections, even when no fixed pin reaches a component -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Spray

variable (S : Spray α)

def kernelEnergy (B : Finset α) (q : α → ℝ) :=
  ∑ z ∈ B, (2 * q z * biasIn D S B q z + q z ^ 2)

def kernelTrace (B : Finset α) (q : α → ℝ) :=
  ∑ z ∈ B, q z * biasIn D S B (source z) z

theorem absent (hs : Covers D S) (hp : ¬ 0 < portion D S B) (a : Toss ι × Toss α) (q : α → ℝ) :
    flag (kept D a = B) = 0 ∧ lost (D.run a.1) B (marks a.2) q = 0 := by
  refine ⟨flag_zero fun h => hp (h ▸ supported D S hs a),?_⟩
  have hn : ¬ One (D.run a.1) B (marks a.2) := by
    rintro ⟨_,y,hy⟩
    exact hp (portion_pos D S hs hy)
  rw [lost,ite_eq_right hn]

theorem integrated_trace (hs : Covers D S) (B : Finset α) (q : α → ℝ) :
    portion D S B * kernelTrace D S B q =
      (blend ι S).eval fun a => lost (D.run a.1) B (marks a.2) q := by
  have hp : 0 ≤ portion D S B := Weighted.eval_nonneg _ fun _ _ => flag_nonneg _
  by_cases hh : 0 < portion D S B
  · simp only [kernelTrace,← trace_sum,Weighted.eval_sum,Weighted.eval_mul,mul_sum]
    exact sum_congr rfl fun z _ => by rw [mul_left_comm,cut_average D S hh]
  rw [le_antisymm (not_lt.mp hh) hp,zero_mul]
  simp only [(absent D S hs hh _ q).2,Weighted.eval_const,zero_mul]

theorem integrated_energy (hs : Covers D S) (B : Finset α) (q : α → ℝ) :
    portion D S B * kernelEnergy D S B q =
      (blend ι S).eval fun a => flag (kept D a = B) * arcPower (D.run a.1) (marks a.2) q +
        2 * lost (D.run a.1) B (marks a.2) q ^ 2 := by
  have hp : 0 ≤ portion D S B := Weighted.eval_nonneg _ fun _ _ => flag_nonneg _
  by_cases hh : 0 < portion D S B
  · unfold kept arcPower
    simp only [← sum_pay,Weighted.eval_sum]
    rw [kernelEnergy,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_add,mul_left_comm,cut_average D S hh,mul_comm _ (q z^2)]
    simp only [pay,Weighted.eval_add,Weighted.eval_mul]
    rfl
  rw [le_antisymm (not_lt.mp hh) hp,zero_mul]
  simp only [(absent D S hs hh _ q).1,(absent D S hs hh _ q).2,zero_mul,
    zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,Weighted.eval_const]

end Mott.Wind.Resolvent
