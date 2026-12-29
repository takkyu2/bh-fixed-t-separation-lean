module

public import Sweep.PinSecond

/-! # First moment from the diagonal of the killed response -/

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


def source (y x : α) : ℝ := if x = y then 1 else 0

theorem at_source (hy : y ∈ B) (f : Perm α) (P : Finset α) :
    cut P (entry f B P (source y)) y =
      flag (mesh f (insert y P) = B) - flag (mesh f P = B) := by
  have hs : out f B P (source y) y = flag (mesh f (insert y P) = B) := by
    unfold out
    rw [sum_eq_single_of_mem y hy]
    · rw [coeff,sent_pin (mem_insert_self _ _),flag_one (mem_singleton_self _)]
      simp [source]
    intro x _ hx
    simp [source,hx]
  rw [step hy,show source y y = 1 by simp [source],one_mul] at hs
  rw [← hs,add_sub_cancel_right]

theorem trace_sum (f : Perm α) (B P : Finset α) (q : α → ℝ) :
    ∑ y ∈ B, q y * cut P (entry f B P (source y)) y = lost f B P q := by
  by_cases hc : mesh f P = B
  · have hn : ¬ One f B P := fun h => h.1 hc
    rw [lost,ite_eq_right hn]
    refine sum_eq_zero fun y hy => ?_
    rw [at_source hy,add_live (show y ∈ mesh f P from hc.symm ▸ hy),sub_self,mul_zero]
  by_cases h : One f B P
  · rw [lost,ite_eq_left h]
    have hs : B.filter (· ∈ B \ mesh f P) = B \ mesh f P := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr sdiff_subset]
    calc
      _ = ∑ y ∈ B, if y ∈ B \ mesh f P then q y else 0 := by
        refine sum_congr rfl fun y hy => ?_
        rw [at_source hy,flag_zero hc,sub_zero,propext (one_insert h)]
        simp [flag]
      _ = _ := by rw [← sum_filter,hs]
  rw [lost,ite_eq_right h]
  refine sum_eq_zero fun y hy => ?_
  have hn : mesh f (insert y P) ≠ B := fun ht => h ⟨hc,y,ht⟩
  rw [at_source hy,flag_zero hc,flag_zero hn,sub_self,mul_zero]

def trace (B P : Finset α) (q : α → ℝ) :=
  ∑ y ∈ B, q y * cut P (field D B P (source y)) y

theorem first (hc : mesh (D.run c) P = B) (q : α → ℝ) :
    chance D B P * trace D B P q =
      (fair ι).law.eval fun a => lost (D.run a) B P q := by
  have hp := chance_pos D hc
  simp only [trace,← trace_sum,Weighted.eval_sum,Weighted.eval_mul,mul_sum]
  exact sum_congr rfl fun y _ => by
    rw [mul_left_comm,← cut_eval,mul_div_cancel₀ _ hp.ne']

end Mott.Wind.Resolvent
