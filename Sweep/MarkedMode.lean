module

public import Sweep.RootMode

/-! # Joint cycle and momentum formula on the full permutation average -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem root_test (w : X → ℝ) (f : ℕ → X → ℝ) (i : Fin n) :
    (∑ σ : SnX n, ∑ x, joint w σ x * f (number σ i) (x i)) =
      (n-1).factorial * ∑ j ∈ range n,
        (∑ a, w a ^ (j+1) * f (j+1) a) * coeff w (n-(j+1)) := by
  calc
    _ = ∑ j ∈ range n, ∑ a, rootMass w i (j+1) a * f (j+1) a := by
      simp only [rootMass,sum_mul]
      conv_rhs =>
        arg 2; ext j
        rw [sum_comm]
        arg 2; ext σ
        rw [sum_comm]
      rw [sum_comm (s := range n)]
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_comm (s := range n)]
      refine sum_congr rfl fun x _ => ?_
      have h := number_pos σ i
      have h' := number_le σ i
      rw [sum_eq_single_of_mem (number σ i-1) (mem_range.mpr (by omega)),Nat.sub_add_cancel h]
      · simp [restricted,ite_mul]
      intro j _ hj
      have : number σ i ≠ j+1 := by omega
      simp [restricted,this]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [sum_mul,mul_sum]
      exact sum_congr rfl fun a _ => by rw [root_formula _ _ _ (mem_range.mp hj)];ring

theorem label_test (w : X → ℝ) (n : ℕ) (f : ℕ → X → ℝ) :
    (∑ σ : SnX n, ∑ x, joint w σ x * ∑ i, f (number σ i) (x i)) / n.factorial =
       ∑ j ∈ range n, (∑ a, w a^(j+1) * f (j+1) a) * coeff w (n-(j+1)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [div_eq_iff (by positivity)]
    simp only [mul_sum]
    conv_lhs =>
      arg 2; ext σ
      rw [sum_comm]
    rw [sum_comm]
    simp only [root_test w f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul]
    ring

def powers (w : X → ℝ) (j : ℕ) := ∑ a, w a^j

theorem coefficient_rule (w : X → ℝ) (n : ℕ) :
    (n:ℝ) * coeff w n =
    ∑ j ∈ range n, powers w (j+1) * coeff w (n-(j+1)) := by
  have ht := label_test w n (fun _ _ => 1)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← sum_mul] at ht
  unfold powers
  rw [← ht, coeff]; ring

theorem coeff_zero (w : X → ℝ) : coeff w 0 = 1 := by
  simp [coeff,joint]

theorem coeff_nn (hw : ∀ a, 0 ≤ w a) (n : ℕ) : 0 ≤ coeff w n := by
  refine div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) (by positivity)
  exact prod_nonneg fun i _ => by split; exact hw _; exact le_rfl

end Bose
end Sweep
