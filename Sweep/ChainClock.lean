module

public import Sweep.ChainLazy

/-! # Real-scale diffusion bound from a one-step dissipation inequality -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {Z : ℕ → ℝ} {a b : ℝ} {t N : ℕ}

theorem telescope (hz : Antitone Z) (hh : ∀ j, Z j ≤ a + b * (Z j - Z (j+1))) (n t : ℕ) :
    (t:ℝ) * Z (n+t) ≤ t * a + b * (Z n - Z (n+t)) := by
  calc
    _ = ∑ _j ∈ range t, Z (n+t) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ j ∈ range t, (a + b * (Z (n+j) - Z (n+j+1))) :=
      sum_le_sum fun j hj => (hz (Nat.add_le_add_left (mem_range.mp hj).le _)).trans (hh _)
    _ = _ := by
      simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,add_assoc]
      rw [sum_range_sub' (fun j => Z (n+j)),add_zero]

theorem shrink (hz : Antitone Z) (hh : ∀ j, Z j ≤ a + b * (Z j - Z (j+1)))
    (hb : 0 ≤ b) (hn : ∀ j, 0 ≤ Z j) (ht : 0 < t) (ht' : 16*b ≤ t) (n : ℕ) :
    Z (n+t) ≤ a + Z n / 16 := by
  have hu := telescope hz hh n t
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr ht)]
  linarith only [hu,mul_nonneg hb (hn (n+t)),mul_le_mul_of_nonneg_right ht' (hn n)]

def clock (B r : ℕ) := 128 * B * r^2

theorem reach {B r : ℕ} (h : 1 < r) :
    clock B ((r+1)/2) + 64*B*r^2 ≤ clock B r := by
  have hu : 2*((r+1)/2)^2 ≤ r^2 := by
    by_cases hh : r = 2
    · subst r; decide
    have ht : 2*((r+1)/2) ≤ r+1 := by omega
    nlinarith only [Nat.pow_le_pow_left ht 2,show 3 ≤ r by omega,
      Nat.mul_le_mul (show 3 ≤ r by omega) (show 0 ≤ r-3 by omega)]
  unfold clock
  nlinarith only [Nat.mul_le_mul_left (64*B) hu]

end Sweep.Chain
