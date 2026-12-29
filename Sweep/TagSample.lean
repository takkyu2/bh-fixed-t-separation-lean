module

public import Sweep.TagDiagonal
public import Sweep.PatchWeight

/-! # Normalized local test and uniform pathwise truncation error -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {L k n m d K : ℕ} {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site L) k}

variable [NeZero K]

def rootedWeight (x : Site L) (k : ℕ) (r t : ℝ) (A : Finset (Film (Site L) K n m)) :=
  diagonalAt x (run (run (tag (k+1) (cubicRates L r) t)) (loads A))

def sample (x : Site L) (d k : ℕ) (r t : ℝ) (A : Finset (Film (Site L) K n m)) :=
  diagonalAt x (run (run (narrow (k+1) x d r t)) (loads A)) / allowance (k+1) r (elapsed n m t)

theorem sample_estimate (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Site L) (d k : ℕ)
    (A : Finset (Film (Site L) K n m)) :
    sample x d k r t A ∈ Set.Icc (0:ℝ) 1 ∧
    |rootedWeight x k r t A - allowance (k+1) r (elapsed n m t) * sample x d k r t A| ≤
      Real.exp (-(d:ℝ)) * allowance (k+1) r (elapsed n m t) := by
  obtain ⟨ha,hb,hc,he⟩ := (film_paid hr ht x d (k+1) (loads A)).diagonal
  have hh := free_cost hr ht x k n m
  have hj := allowance_pos (k+1) r (elapsed n m t)
  unfold sample rootedWeight
  rw [mul_div_cancel₀ _ hj.ne',abs_of_nonneg (sub_nonneg.mpr hb)]
  exact ⟨⟨div_nonneg ha hj.le,(div_le_one hj).mpr (hb.trans (hc.trans hh))⟩,
    he.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)⟩

def ball (x : Site L) (d : ℕ) : Finset (Site L) := univ.filter fun y => separation x y ≤ d

@[simp] theorem mem_ball {y : Site L} : y ∈ ball x d ↔ separation x y ≤ d := by simp [ball]

theorem charge_at (u : Site L → ℕ) (a : Config (Site L) k) :
    price u a = potential (occupation a) + ∑ i, (u (a i):ℝ) := by
  rw [price]
  congr 1
  simp only [number_eq_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,
    ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

end Mott.Tags

