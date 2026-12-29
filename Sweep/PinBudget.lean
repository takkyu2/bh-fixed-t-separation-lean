module

public import Sweep.PinScale

/-! # A direct observable upper bound from the pin energies at all scales -/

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

def budget (S : Spray α) (q : α → ℝ) :=
  S.law.eval fun a =>
    (fair ι).law.eval fun c => energy D (mesh (D.run c) (marks a)) (marks a) q

theorem single_le (hb : D.Built) (P : Finset α) (q : α → ℝ) :
    ((fair ι).law.eval fun c => ∑ z ∈ P, arc (D.run c) P q z ^ 2) ≤
      (fair ι).law.eval fun c => energy D (mesh (D.run c) P) P q := by
  have h := full_second D hb P (fun _ => 1) (fun _ => q)
  simp only [one_mul] at h
  rw [h]
  exact Weighted.eval_mono _ fun _ _ => le_add_of_nonneg_right
    (mul_nonneg zero_le_two (sum_nonneg fun _ _ => sq_nonneg _))

theorem one_budget (hb : D.Built) (S : Spray α) (q : α → ℝ) :
    ((fair ι).law.eval fun c => soloSum S (D.run c) q) ≤ budget D S q := by
  refine ((fair ι).law.eval_mono (fun c _ => soloSum_le S (D.run c) q)).trans ?_
  rw [Weighted.eval_swap _ _ (fun c a =>
    ∑ z ∈ marks a, arc (D.run c) (marks a) q z ^ 2)]
  exact S.law.eval_mono fun a _ => single_le D hb _ _

def scaled (T : Finset α) (J : ℕ) (q : α → ℝ) :=
  8 * ∑ j ∈ range (J+1), budget D (scale T j) q

theorem scaled_bound (hb : D.Built) (T : Finset α) {J : ℕ}
    (ht : ∀ c, transversal (D.run c) T) (hJ : T.card ≤ 2^J) (q : α → ℝ) :
    ((fair ι).law.eval fun c => self q (D.run c)) ≤ scaled D T J q := by
  refine ((fair ι).law.eval_mono (fun c _ => scale_sum T (ht c) hJ q)).trans ?_
  rw [Weighted.eval_mul,Weighted.eval_sum _ (range (J+1))
    (fun j c => soloSum (scale T j) (D.run c) q)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => one_budget D hb _ _) (by norm_num)

def band (f : Perm α) (T : Finset α) (j : ℕ) :=
  (loops f).filter fun C => 2^j ≤ 2*(C ∩ T).card ∧ (C ∩ T).card ≤ 2^j

theorem band_bound (hb : D.Built) (T : Finset α) (j : ℕ) (q : α → ℝ) :
    ((fair ι).law.eval fun c => ∑ C ∈ band (D.run c) T j, cost q C) ≤
      8 * budget D (scale T j) q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_budget D hb _ q) (by norm_num))
  rw [← Weighted.eval_mul]
  refine (fair ι).law.eval_mono fun c _ => ?_
  rw [band,sum_filter,soloSum,mul_sum]
  refine sum_le_sum fun C hc => ?_
  split
  next h =>
    have hr := active_rate T hc h.1 h.2
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (cost_nonneg _ _) (by linarith)
  exact mul_nonneg (by norm_num) (mul_nonneg (cost_nonneg _ _) (alone_nonneg _ _ _))

end Mott.Wind.Resolvent
