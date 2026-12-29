module

public import Sweep.ModeVariance

/-! # Zero-mode occupation in the fixed-number ensemble -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def portion (w : X → ℝ) (n k : ℕ) := excited w k / coeff w n
def ratio (w : X → ℝ) (n j : ℕ) := coeff w (n-(j+1)) / coeff w n

theorem ratio_bounds (hw : ∀ j, 0 ≤ q w j) (n j : ℕ) :
    0 ≤ ratio w n j ∧ ratio w n j ≤ 1 :=
  ⟨div_nonneg (coeff_pos hw _).le (coeff_pos hw _).le,
    (div_le_one (coeff_pos hw _)).mpr (coeff_mono hw (Nat.sub_le _ _))⟩

theorem portion_nn (hw : ∀ j, 0 ≤ q w j) (n k : ℕ) : 0 ≤ portion w n k :=
  div_nonneg (exc_nn hw _) (coeff_pos hw _).le

theorem portion_sum (hw : ∀ j, 0 ≤ q w j) (n : ℕ) :
    ∑ k ∈ range (n+1), portion w n k = 1 := by
  simp only [portion,← sum_div,coeff_sum,div_self (coeff_pos hw _).ne']

theorem portion_spread (hw : ∀ j, 0 ≤ q w j) (hn : meanCount w n ≤ n) :
    ∑ k ∈ range (n+1), portion w n k * ((k:ℝ)-meanCount w n)^2 ≤ spreadCount w n := by
  simp only [portion,div_mul_eq_mul_div,← sum_div]
  exact (div_le_iff₀ (coeff_pos hw n)).mpr (deviation hw hn)

theorem ratio_at (w : X → ℝ) (hj : j < n) :
    ratio w n j = ∑ k ∈ range (n-j), portion w n k := by
  simp only [ratio,portion,← sum_div]
  rw [show n-j = (n-(j+1))+1 by omega,coeff_sum]

theorem ground_test (w : X → ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range n, f j * ratio w n j =
    ∑ k ∈ range (n+1), portion w n k * ∑ j ∈ range (n-k), f j := by
  have hs (j) (hj : j ∈ range n) :
      f j * ratio w n j =
      ∑ k ∈ range (n+1), if j+k < n then portion w n k * f j else 0 := by
    rw [ratio_at w (mem_range.mp hj),mul_sum,← sum_filter]
    have he : (range (n+1)).filter (fun k => j+k < n) = range (n-j) := by
      ext; simp only [mem_filter,mem_range];omega
    rw [he]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_congr rfl hs,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter,mul_sum]
  have he : (range n).filter (fun j => j+k < n) = range (n-k) := by
    ext; simp only [mem_filter,mem_range];omega
  rw [he]

theorem ground_first (w : X → ℝ) (n : ℕ) :
    ∑ j ∈ range n, ratio w n j =
    ∑ k ∈ range (n+1), portion w n k * ((n:ℝ)-k) := by
  have ht := ground_test w n (fun _ => 1)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,card_range] at ht
  refine ht.trans (sum_congr rfl fun k hk => ?_)
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem ground_second (w : X → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (j:ℝ) * ratio w n j =
    ∑ k ∈ range (n+1), portion w n k * (((n:ℝ)-k)*(n-k-1)/2) := by
  have hs (l : ℕ) : ∑ j ∈ range l, (j:ℝ) = (l:ℝ)*(l-1)/2 := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ,ih,Nat.cast_succ];ring
  refine (ground_test w n (fun j => j)).trans (sum_congr rfl fun k hk => ?_)
  rw [hs,Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hk))]

end Bose
end Sweep
