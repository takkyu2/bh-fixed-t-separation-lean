module

public import Sweep.HeatShape

/-! # Bounds at both large and small heat times relative to the side squared -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def stepSum (a : ℝ) (m : ℕ) := ∑ j ∈ range m, Real.exp (-a * (j+1:ℕ))

theorem step_nn (a : ℝ) (m : ℕ) : 0 ≤ stepSum a m :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem telescoping (a : ℝ) (m : ℕ) :
    (Real.exp a-1) * stepSum a m ≤ 1 := by
  rw [stepSum,mul_sum]
  have hh (j : ℕ) :
      (Real.exp a-1) * Real.exp (-a * (j+1:ℕ)) =
      Real.exp (-a*j) - Real.exp (-a*(j+1:ℕ)) := by
    rw [sub_mul,one_mul,← Real.exp_add]
    push_cast; ring_nf
  simp_rw [hh]
  rw [sum_range_sub' (fun j : ℕ => Real.exp (-a*j))]
  simpa using (sub_le_self 1 (Real.exp_pos (-a*m)).le)

theorem step_upper {a : ℝ} (ha : 0 < a) (m : ℕ) :
    stepSum a m ≤ 1/a ∧ stepSum a m ≤ 6/a^3 := by
  have h := telescoping a m
  have h₁ : a ≤ Real.exp a-1 := by linarith [Real.add_one_le_exp a]
  have h₂ : a^3 ≤ 6*(Real.exp a-1) := by
    have ht := Real.sum_le_exp_of_nonneg ha.le 4
    norm_num [sum_range_succ,Nat.factorial] at ht
    nlinarith only [ht,ha]
  constructor
  · rw [le_div_iff₀ ha,mul_comm]
    exact (mul_le_mul_of_nonneg_right h₁ (step_nn a m)).trans h
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right h₂ (step_nn a m)) ?_
  rw [mul_assoc]
  linarith only [h]

def peak (L : ℕ) (t : ℝ) := ∑ k : Fin L, heatLine t (angle k)

theorem one_peak {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ peak (n+1) t - 1 ∧
    peak (n+1) t - 1 ≤ 6 * stepSum (Real.sqrt t / ((n+1:ℕ):ℝ)) n := by
  rw [peak,Fin.sum_univ_succ]
  have hh : heatLine t (angle (0:Fin (n+1))) = 1 := by simp [heatLine,angle,bandEnergy]
  rw [hh,add_sub_cancel_left]
  refine ⟨sum_nonneg fun _ _ => (Real.exp_pos _).le,?_⟩
  let a := Real.sqrt t / ((n+1:ℕ):ℝ)
  let f := fun j : ℕ => Real.exp (-a * (j+1:ℕ))
  have he : (∑ i : Fin n, (f i.val + f (n-1-i.val))) = 2*stepSum a n := by
    rw [sum_add_distrib,Fin.sum_univ_eq_sum_range,
      Fin.sum_univ_eq_sum_range (fun j => f (n-1-j)),sum_range_reflect, two_mul]
    rfl
  apply le_trans (b := 3 * ∑ i : Fin n, (f i.val + f (n-1-i.val)))
  · rw [mul_sum]
    refine sum_le_sum fun i _ => (linear_heat ht i.succ).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hr : radius i.succ = min (i.val+1) (n-1-i.val+1) := by
      unfold radius
      rw [Fin.val_succ]
      omega
    rw [hr]
    rcases min_choice (i.val+1) (n-1-i.val+1) with h|h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [he]
  change 3 * (2 * stepSum a n) ≤ 6 * stepSum a n
  exact le_of_eq (by ring)

end Bose
end Sweep
