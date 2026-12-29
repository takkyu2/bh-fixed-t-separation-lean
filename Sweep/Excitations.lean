module

public import Sweep.MarkedMode

/-! # Separating a single zero-energy mode without changing the particle number -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def q (w : X → ℝ) (j : ℕ) := powers w (j+1) - 1

def excited (w : X → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => coeff w (n+1) - coeff w n

theorem coeff_sum (w : X → ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), excited w k = coeff w n := by
  induction n with
  | zero => simp [excited,coeff_zero]
  | succ n ih => rw [sum_range_succ,ih,excited]; ring

theorem q_nn (hw : ∀ a, 0 ≤ w a) (hz : ∃ a, w a = 1) (j : ℕ) : 0 ≤ q w j := by
  obtain ⟨a,ha⟩ := hz
  rw [q,sub_nonneg]
  refine le_trans ?_ (single_le_sum (s := univ) (f := fun b => w b ^ (j+1))
    (fun i _ => pow_nonneg (hw i) _) (mem_univ a))
  rw [ha,one_pow]

theorem diff_rule (w : X → ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), powers w (j+1) * excited w (n-j) =
    ((n:ℝ)+1) * coeff w (n+1) - n * coeff w n := by
  have ht := coefficient_rule w (n+1)
  rw [Nat.cast_succ] at ht
  rw [ht,coefficient_rule,sum_range_succ,sum_range_succ (fun j => powers w (j+1) * coeff w (n+1-(j+1)))]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, excited.eq_1,coeff_zero]
  rw [add_sub_right_comm,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [show n-j = (n-(j+1))+1 by omega,excited.eq_2]
  ring

theorem exc_rule (w : X → ℝ) (n : ℕ) :
    n * excited w n = ∑ j ∈ range n, q w j * excited w (n-(j+1)) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_succ_eq_sub,q,sub_mul,one_mul,sum_sub_distrib,diff_rule]
    have hr := sum_range_reflect (excited w) (n+1)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr,coeff_sum,excited,Nat.cast_succ]
    ring

theorem exc_nn (hw : ∀ j, 0 ≤ q w j) (n : ℕ) : 0 ≤ excited w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,excited]
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (n:ℝ))
    rw [exc_rule]
    exact sum_nonneg fun j _ => mul_nonneg (hw j) (ih _ (by omega))

theorem coeff_mono (hw : ∀ j, 0 ≤ q w j) : Monotone (coeff w) := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact sub_nonneg.mp (show 0 ≤ coeff w (n+1) - coeff w n from exc_nn hw (n+1))

theorem coeff_pos (hw : ∀ j, 0 ≤ q w j) (n : ℕ) : 0 < coeff w n :=
  zero_lt_one.trans_le ((coeff_zero w).symm.le.trans (coeff_mono hw (Nat.zero_le n)))

end Bose
end Sweep
