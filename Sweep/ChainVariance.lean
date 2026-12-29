module

public import Sweep.ChainMean

/-! # Exact evolution of the second moment and the square of the mean -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

variable {q : X → ℝ} {F G : ℝ → ℝ}

theorem travel_step (hk : Markov K) (q : X → ℝ) (n : ℕ) (x : X) :
    travel K q (n+1) x = (travel K q n x + (K *ᵥ travel K q n) x)/2 +
      q x ^ 2/2 + q x * (K *ᵥ carry K q n) x := by
  change start K q (n+1) (fun a => a^2) x = _
  have he (z : X) : start K q n (fun a => (q x + a)^2) z =
      q x ^ 2 + 2 * q x * carry K q n z + travel K q n z := by
    simp only [add_sq]
    rw [start_add K q n (fun a => q x ^ 2 + 2 * q x * a) (fun a => a^2),
      start_add K q n (fun _ => q x ^ 2) (fun a => 2 * q x * a),
      start_smul K q n (2 * q x) (fun a => a),start_mass hk]
    rfl
  rw [start_step]
  simp only [he,mul_add,sum_add_distrib,← sum_mul,hk.2.1,one_mul,
    mul_left_comm (K x _) (2*q x),← mul_sum,mulVec,dotProduct]
  change (travel K q n x + _) / 2 = _
  ring

theorem cost_step (hk : Markov K) (q : X → ℝ) (n : ℕ) :
    cost K q (n+1) = cost K q n + square q / 2 + ∑ x, q x * (K *ᵥ carry K q n) x := by
  simp only [cost,travel_step hk,sum_add_distrib,← sum_div,hk.invariant,square]
  ring

variable [DecidableEq X]

theorem carry_square (hk : Markov K) (q : X → ℝ) (n : ℕ) :
    square (carry K q (n+1)) =
      square (slow K *ᵥ carry K q n) + square q / 4 +
      ((∑ x, q x * carry K q n x) + (∑ x, q x * (K *ᵥ carry K q n) x))/2 := by
  simp only [square,carry_step hk,slow_apply,← sum_add_distrib]
  simp only [sum_div,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Sweep.Chain
