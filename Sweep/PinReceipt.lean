module

public import Sweep.PinFree

/-! # Uncentered arc rewards and the one-loop correction before averaging -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


/-- Half-open arcs labeled by their terminal mark. Start a walk at y and
assign its reward to the first subsequent pin, even if that pin is y itself. -/
def arc (f : Perm α) (P : Finset α) (q : α → ℝ) (z : α) :=
  ∑ y ∈ mesh f P, if nextPin f (insert y P) y = z then q y else 0

theorem arrival_iff (hz : z ∈ P) (f : Perm α) (y : α) :
    sent f (insert y P) {y} (f.symm z) = flag (nextPin f (insert y P) y = z) := by
  refine congrArg flag (propext ?_)
  have ha := next_arrival f (mem_insert_self y P)
  constructor
  · rintro ⟨i,hi,h⟩
    rw [mem_singleton.mp hi] at h
    exact ha.unique ⟨mem_insert_of_mem hz,h⟩
  rintro rfl
  exact ⟨_,mem_singleton_self _,ha.2⟩

theorem entry_eq (hc : mesh f P = B) (hz : z ∈ P) (q : α → ℝ) :
    entry f B P q z = arc f P q z := by
  subst B
  refine sum_congr rfl fun y hy => ?_
  rw [coeff,add_live hy,flag_one rfl,one_mul,arrival_iff hz]
  simp [flag]

omit [Fintype α] in
theorem cut_square (hp : P ⊆ B) (u : α → ℝ) :
    ∑ z ∈ B, (u z ^ 2 - cut P u z ^ 2) = ∑ z ∈ P, u z ^ 2 := by
  calc
    _ = ∑ z ∈ B, if z ∈ P then u z ^ 2 else 0 := by
      refine sum_congr rfl fun z _ => ?_
      by_cases h : z ∈ P <;> simp [cut,h]
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hp]

def pay (f : Perm α) (B P : Finset α) (q : α → ℝ) (z : α) :=
  2 * q z * cut P (entry f B P q) z + q z ^ 2 * flag (mesh f P = B)

theorem sum_pay (f : Perm α) (B P : Finset α) (q : α → ℝ) :
    ∑ z ∈ B, pay f B P q z =
      flag (mesh f P = B) * (∑ z ∈ P, arc f P q z ^ 2) + 2 * lost f B P q ^ 2 := by
  by_cases hc : mesh f P = B
  · have hn : ¬ One f B P := fun h => h.1 hc
    have hp : P ⊆ B := hc ▸ marked _ _
    have hsum : ∑ z ∈ B, out f B P q z ^ 2 = ∑ z ∈ B, entry f B P q z ^ 2 := by
      rw [← rotate hc (fun z => entry f B P q z ^ 2)]
      simp [entry]
    rw [flag_one hc,one_mul,lost,ite_eq_right hn,zero_pow (by decide),mul_zero,add_zero]
    calc
      _ = ∑ z ∈ B, (out f B P q z ^ 2 - cut P (entry f B P q) z ^ 2) := by
        refine sum_congr rfl fun z hz => ?_
        rw [pay,step hz,flag_one hc]; ring
      _ = _ := by
        rw [sum_sub_distrib,hsum,← sum_sub_distrib,cut_square hp]
        exact sum_congr rfl fun z hz => by rw [entry_eq hc hz]
  rw [flag_zero hc,zero_mul,zero_add,← off_sum hc, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [pay,step hz,flag_zero hc]; ring

end Mott.Wind.Resolvent
