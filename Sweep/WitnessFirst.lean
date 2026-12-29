module

public import Sweep.WitnessControl

/-! # Cost of the first random refinement depends on the length of each loop -/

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




def oneBill (f : Perm α) (q : α → ℝ) (C P : Finset α) :=
  (∑ x ∈ C ∩ P, flow q (shard f P x)^2) + if Disjoint C P then flow q C ^ 2 else 0

theorem bill_pos (f : Perm α) (q : α → ℝ) (C P : Finset α) : 0 ≤ oneBill f q C P := by
  refine add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) ?_
  split <;> positivity

theorem empty_parts (f : Perm α) : fragments f ∅ = loops f := by simp [fragments,dark]

theorem one_sum (f : Perm α) (q : α → ℝ) (P : Finset α) :
    pieces f q P = ∑ C ∈ loops f, oneBill f q C P := by
  rw [pieces_eq]
  unfold oneBill
  rw [sum_add_distrib,← sum_filter]
  have hh := fragment_collect f ∅ P (fun x => flow q (shard f P x)^2)
  rw [empty_parts] at hh
  rw [hh]
  rfl

theorem one_join (hc : C ∈ loops f) (P : Finset α) (q : α → ℝ) :
    flow q C ^ 2 ≤ (#(C ∩ P)+1:ℝ) * oneBill f q C P := by
  by_cases hd : Disjoint C P
  · simp [oneBill,hd,disjoint_iff_inter_eq_empty.mp hd]
  rw [fragment_split (by rwa [empty_parts] : C ∈ fragments f ∅) (empty_subset P) hd,
    oneBill,ite_eq_right hd,add_zero]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (sum_nonneg fun _ _ => sq_nonneg _))

theorem pin_count (hr : ∀ i, S.p i = r) (C : Finset α) :
    S.law.eval (fun y => (#(C ∩ marks y):ℝ)) = #C * r := by
  have he (y : Toss α) : (#(C ∩ marks y):ℝ) = ∑ i ∈ C, flag (i ∈ marks y) := by
    rw [← filter_mem_eq_inter]
    simp [flag]
  simp only [he,Weighted.eval_sum]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun i _ => ?_
  rw [← S.resample i,← hr i]
  refine (S.law.eval_congr (g := fun _ => S.p i) (fun y _ => ?_)).trans
    (by simp [Weighted.eval_const])
  simp [both,setBit,flag]

theorem one_mean (hr : ∀ i, S.p i = r) (hp : 0 < r) (hc : C ∈ loops f) (q : α → ℝ) :
    flow q C ^ 2 ≤ (#C*r+1:ℝ) * S.law.eval (fun y => oneBill f q C (marks y)) := by
  let u := (#C*r+1:ℝ)
  let w := flow q C ^ 2
  have hw : 0 ≤ w := sq_nonneg _
  have hh (P : Finset α) :
      2*u*w ≤ u^2*oneBill f q C P + (#(C ∩ P)+1:ℝ)*w := by
    have hv : (0:ℝ) < #(C ∩ P)+1 := by positivity
    rw [← mul_le_mul_iff_right₀ hv]
    linarith only [mul_le_mul_of_nonneg_left (one_join hc P q) (sq_nonneg u),
      mul_nonneg (sq_nonneg (u-(#(C ∩ P)+1:ℝ))) hw]
  have he := S.law.eval_mono fun y _ => hh (marks y)
  rw [Weighted.eval_const,total,mul_one,Weighted.eval_add,Weighted.eval_mul,Weighted.eval_right,
    Weighted.eval_add,pin_count S hr,Weighted.eval_const,total,mul_one] at he
  change 2*u*w ≤ u^2*_ + u*w at he
  rw [← mul_le_mul_iff_right₀ (show 0 < u by unfold u; positivity)]
  change u*w ≤ u*(u*_)
  linarith only [he]

end Mott.Wind.Resolvent
