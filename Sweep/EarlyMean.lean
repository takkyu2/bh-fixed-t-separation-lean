module

public import Sweep.EarlyTotal

/-! # Integrated early-stop cost at a fixed coarse density -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}

variable {γ E : ℝ}


def selfMean (q : α → ℝ) := (fair ι).law.eval fun c => self q (D.run c)

def earlyBudget (N n : ℕ) (r γ X Y : ℝ) :=
  r*n*X + γ*Y + γ⁻¹ * (N*(n:ℝ)*r^2)

theorem early_mean (hr : ∀ x, S.p x = r) (hp : 0 ≤ r) (hγ : 0 < γ)
    (n : ℕ) (q : α → ℝ) :
    earlyMean D S n q ≤ earlyBudget (Fintype.card α) n r γ (selfMean D q) (probesSquare D S q) := by
  unfold earlyMean earlyBudget selfMean probesSquare
  rw [blend,Weighted.paired_eval,Weighted.paired_eval]
  have hh := (fair ι).law.eval_mono fun c _ => early_average S hr hp hγ (D.run c) n q
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,
    Weighted.const_eval _ (fair ι).total] at hh
  exact hh

theorem pair_spray_sum (hr : ∀ x, S.p x = r) (w : α → α → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) :
    S.law.eval (fun u => ∑ x ∈ marks u, ∑ y ∈ (marks u).erase x, w x y) ≤
      r^2 * ∑ x, ∑ y, w x y := by
  let A := fun x y (u : Toss α) => x ∈ marks u ∧ y ∈ marks u ∧ x ≠ y
  have hh (x y) : S.law.event (A x y) ≤ r^2 := by
    by_cases h : x = y
    · simp [A,h,Weighted.event_flag,flag,Weighted.eval_const,sq_nonneg]
    refine (S.law.event_mono fun u _ hu =>
      show x ∈ marks u ∧ y ∈ marks u from ⟨hu.1,hu.2.1⟩).trans ?_
    rw [spray_pair S h,hr,hr,sq]
  have he (u : Toss α) :
      (∑ x ∈ marks u, ∑ y ∈ (marks u).erase x, w x y) =
      ∑ x, ∑ y, flag (A x y u) * w x y := by
    conv_lhs => rw [← univ_inter (marks u),← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ marks u
    · rw [ite_eq_left hx,filter_mem_eq_inter,univ_inter]
      conv_lhs => rw [← univ_inter ((marks u).erase x),← filter_mem_eq_inter,sum_filter]
      simp only [A,hx,true_and,mem_erase,ne_comm (a := x),and_comm,flag,ite_mul,one_mul,zero_mul]
    simp only [A,hx,flag,false_and,ite_false,zero_mul,sum_const_zero]
  simp only [he,Weighted.eval_sum,Weighted.eval_right,← Weighted.event_flag,mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hh x y) (hw x y)

end Mott.Wind.Resolvent
