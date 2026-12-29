module

public import Sweep.ShardJoint

/-! # Uniform control of accumulated losses over the dyadic scales -/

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


open Spray TestSet
variable (S : Spray α) (G : TestSet α) {r η : ℝ} {k J n : ℕ}


theorem loss_power (hJ : 1 ≤ J) : (1+2/(J:ℝ))^J ≤ 9 := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+2/J)
    (by linarith only [Real.add_one_le_exp (2/(J:ℝ))] : 1 + 2/(J:ℝ) ≤ Real.exp (2/J)) J
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hj.ne'] at hh
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  exact hh.trans he

theorem dyadic_loss {u : ℝ → ℝ} {A C : ℝ} (hJ : 1 ≤ J) (hη : 0 < η) (hu : η ≤ 1/2)
    (hN : 1 ≤ (2:ℝ)^J*η) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hf : ∀ r, η ≤ r → r ≤ 1/2 → 1/4 ≤ r → u r ≤ A)
    (hd : ∀ r, η ≤ r → r < 1/4 → u r ≤ (1+2/(J:ℝ))*u (2*r) + C) :
    u η ≤ 9*(A + J*C) := by
  let t := 1+2/(J:ℝ)
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hm (n : ℕ) (r : ℝ) (hl : η ≤ r) (hr : r ≤ 1/2) (hn : 1 ≤ (2:ℝ)^n*r) :
      u r ≤ t^n * (A + n*C) := by
    induction n generalizing r with
    | zero => simp only [pow_zero,one_mul] at hn; linarith
    | succ n ih =>
      have hv : 1 ≤ t^(n+1) := one_le_pow₀ ht
      rcases le_or_gt (1/4) r with h|h
      · refine (hf r hl hr h).trans ?_
        exact (le_add_of_nonneg_right (by positivity)).trans
          (le_mul_of_one_le_left (by positivity) hv)
      have hh := hd r hl h
      have hr' := ih (2*r) (by linarith) (by linarith) (by rwa [pow_succ,mul_assoc] at hn)
      have hp : 0 ≤ t := zero_le_one.trans ht
      refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hr' hp)
        (le_mul_of_one_le_left hc hv)).trans_eq ?_)
      push_cast; ring
  exact (hm J η le_rfl hu hN).trans (mul_le_mul_of_nonneg_right (loss_power hJ) (by positivity))

end Mott.Wind.Resolvent
