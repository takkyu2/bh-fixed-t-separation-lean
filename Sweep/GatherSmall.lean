module

public import Sweep.GatherCost

/-! # Dyadic sampling of missed loops with a positive lower cutoff -/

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

variable {r η : ℝ} {n k : ℕ}


def sprayGrid (η : ℝ) (n : ℕ) :=
  (range (n+1)).filter fun j => η ≤ 1/(2*2^j)

omit [Fintype α] in
theorem eligible {m : ℕ} (hp : 0 < η) (hn : 1 ≤ (2:ℝ)^n*η)
    (hm : 0 < m) (hs : 4*(m:ℝ)*η < 1) :
    ∃ j ∈ sprayGrid η n, 2^j ≤ 2*m ∧ m ≤ 2^j := by
  have hm' : (m:ℝ) ≤ 2^n := le_of_mul_le_mul_right (by linarith) hp
  obtain ⟨j,hj,hl,hh⟩ := dyad hm (by exact_mod_cast hm' : m ≤ 2^n)
  have hh' : (2:ℝ)^j ≤ 2*m := by exact_mod_cast hl
  exact ⟨j,mem_filter.mpr ⟨hj,(le_div_iff₀ (by positivity)).mpr
    (by linarith only [hs,mul_le_mul_of_nonneg_left hh' hp.le])⟩,hl,hh⟩

theorem miss_weight (hr : ∀ z, S.p z = 16*η) (hp : 0 < η) (hu : 16*η ≤ 1/2)
    (hn : 1 ≤ (2:ℝ)^n*η) (hc : C ∈ loops f) :
    S.law.eval (fun a => flag (Disjoint C (marks a))) ≤
      1/4 + 8*∑ j ∈ sprayGrid η n, alone (scale univ j) f C := by
  by_cases hs : 4*(#C:ℝ)*η < 1
  · have h₁ : 0 < #C := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hc
      exact card_pos.mpr ⟨_,own f x⟩
    obtain ⟨j,hj,hl,hh⟩ := eligible hp hn h₁ hs
    have h₂ := active_rate univ hc (by rwa [inter_univ] : 2^j ≤ 2*#(C ∩ univ))
      (by rwa [inter_univ])
    have h₃ := single_le_sum (s := sprayGrid η n)
      (f := fun l => alone (scale univ l) f C) (fun _ _ => alone_nonneg _ _ _) hj
    refine le_trans (S.law.eval_upper (S.total) (fun _ _ => (show flag _ ≤ 1 by unfold flag; split <;> norm_num))) ?_
    linarith only [h₂,h₃]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => alone_nonneg _ _ _)))
  rw [← Weighted.event_flag,void_law S hr]
  have he : 1-16*η ≤ Real.exp (-(16*η)) := by linarith only [Real.add_one_le_exp (-(16*η))]
  apply (pow_le_pow_left₀ (by linarith : 0 ≤ 1-16*η) he #C).trans
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hs,Real.add_one_le_exp ((#C:ℝ)*(16*η))])

end Mott.Wind.Resolvent
