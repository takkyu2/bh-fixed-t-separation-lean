module

public import Sweep.Excitations

/-! # Variance around the finite unconditioned excitation sum -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem triangle (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ range (n+1), ∑ j ∈ range k, f j (k-(j+1)) =
    ∑ j ∈ range n, ∑ l ∈ range (n-j), f j l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun j => ∑ l ∈ range (n+1-j), f j l),
      sum_range_succ (fun j => f j (n+1-(j+1))),← add_assoc,← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have h := mem_range.mp hj
      rw [show n+1-j=n-j+1 by omega,sum_range_succ,Nat.succ_sub_succ_eq_sub]
    simp

def meanCount (w : X → ℝ) (n : ℕ) := ∑ j ∈ range n, q w j

def spreadCount (w : X → ℝ) (n : ℕ) := ∑ j ∈ range n, q w j * (j+1:ℕ)

theorem shift_count (w : X → ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range (n+1), k * excited w k * f k) =
     ∑ j ∈ range n, q w j * ∑ l ∈ range (n-j), excited w l * f (l+j+1) := by
  simp only [exc_rule,sum_mul,mul_sum,← mul_assoc]
  refine Eq.trans ?_ (triangle n (fun j l => q w j * excited w l * f (l+j+1)))
  refine sum_congr rfl fun k _ => sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [show k-(j+1)+j+1=k by omega]

theorem deviation (hw : ∀ j, 0 ≤ q w j) (hn : meanCount w n ≤ n) :
    (∑ k ∈ range (n+1), excited w k * ((k:ℝ)-meanCount w n)^2) ≤
      spreadCount w n * coeff w n := by
  let a := meanCount w n
  let f : ℕ → ℝ := fun k => (k:ℝ)-a
  let S := ∑ k ∈ range (n+1), excited w k * f k
  have hb (j : ℕ) :
      (∑ l ∈ range (n-j), excited w l * f (l+j+1)) ≤ S + (j+1:ℕ) * coeff w n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n-j ≤ n+1))
      (fun l _ hl => mul_nonneg (exc_nn hw l) (sub_nonneg.mpr ?_))) ?_
    · rw [mem_range,not_lt] at hl
      exact hn.trans (Nat.cast_le.mpr (by omega))
    rw [← coeff_sum, mul_sum]
    unfold S
    rw [← sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun l _ => ?_)
    unfold f
    push_cast
    ring
  have ht := sum_le_sum (s := range n) fun j _ =>
    mul_le_mul_of_nonneg_left (hb j) (hw j)
  rw [← shift_count] at ht
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul] at ht
  apply le_of_add_le_add_right (a := meanCount w n * S)
  refine le_trans ?_ (ht.trans_eq (by unfold meanCount spreadCount;ring))
  unfold S
  rw [mul_sum,← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun k _ => ?_)
  unfold f a
  ring

end Bose
end Sweep
