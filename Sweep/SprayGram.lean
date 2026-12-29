module

public import Sweep.SpraySum
public import Mott.CycleVector

/-! # Squared occupation profiles indexed by the actual orbits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

variable {β : Type} [Fintype β] [DecidableEq β]

def group (f : Perm α) (i : α) := univ.filter fun j => f.SameCycle i j

theorem group_eq (f : Perm α) (i j : α) : group f i = group f j ↔ f.SameCycle i j := by
  constructor
  · intro h
    have hj : j ∈ group f i := by
      rw [h]; exact mem_filter.mpr ⟨mem_univ _,.rfl⟩
    exact (mem_filter.mp hj).2
  intro h
  ext z
  simp only [group,mem_filter,mem_univ,true_and]
  exact ⟨h.symm.trans,h.trans⟩

omit [DecidableEq α] in
theorem expand (key : α → β) (w : α → ℝ) :
    squares key w = ∑ i, w i * ∑ j, w j * flag (key i = key j) := by
  have he (a : β) :
      (∑ i with key i = a, w i)^2 =
        ∑ i, w i * flag (key i = a) * ∑ j, w j * flag (key j = a) := by
    rw [sq,← sum_mul]
    simp only [flag,mul_ite,mul_one,mul_zero,sum_filter]
  rw [squares]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (key i) (mem_univ _),flag_one rfl,mul_one]
  · exact congrArg (w i * ·) (sum_congr rfl fun j _ => by rw [eq_comm (a := key j)])
  intro a _ hn
  rw [flag_zero (Ne.symm hn),mul_zero,zero_mul]

omit [DecidableEq α] in
theorem l1 (key : α → β) (w : α → ℝ) :
    squares key w ≤ (∑ i, |w i|)^2 := by
  rw [expand,sq,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← mul_assoc]
    exact (le_abs_self _).trans (by
      rw [abs_mul,abs_mul,abs_of_nonneg (flag_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (flag_unit _).2)

omit [DecidableEq α] in
theorem scale (key : α → β) (w : α → ℝ) (t : ℝ) :
    squares key (fun i => t * w i) = t^2 * squares key w := by
  simp only [squares,← mul_sum,mul_pow]

omit [DecidableEq α] in
theorem triangle (key : α → β) (w v : α → ℝ) :
    squares key w ≤ 2 * squares key v + 2 * squares key (fun i => w i - v i) := by
  simp only [squares,sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun a _ => by
    linarith only [sq_nonneg ((∑ i with key i = a, w i) - 2*(∑ i with key i = a, v i))]

end Spray
end Mott
