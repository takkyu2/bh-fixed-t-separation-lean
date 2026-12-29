module

public import Sweep.CancelPair

/-! # Bounding the weighted residual by arc powers and prefix signal costs -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}


theorem opposite_pair (he : FlipAt f g a b) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (ha : a ∈ Mott.Marks.start f P n x) (hb : b ∈ Mott.Marks.start f P n y)
    (ht : 0 < e) (hu : e ≤ 1) (q : α → ℝ) :
    |signedPair f P q x y + signedPair g P q x y| ≤ e * arcCost f P q x y +
      6*e⁻¹*(signal f P q a ^ 2 + signal f P q b ^ 2) := by
  rw [signedPair,signedPair,sign_flip he (has_arc hx ha) (has_arc hy hb) hn,
    mul_assoc,mul_assoc,neg_mul,← sub_eq_add_neg,← mul_sub,abs_mul,sign_abs,one_mul]
  exact product_shift ht hu (charge_shift he hx hy hn ha hb hx q)
    (charge_shift he hx hy hn ha hb hy q)

theorem damped_bound (hb : D.Built) (hΛ : 0 < Λ)
    (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) (ht : 0 < e) (hu : e ≤ 1)
    (U : Finset α) (q : α → ℝ) (n : ℕ) (z : α) (c : Toss ι) :
    |dampedPair D P U q n Λ x y z c| ≤
      conductance D P U n Λ x y z c * (e * arcCost (D.run c) P q x y) +
      6*e⁻¹*strengthCap α n Λ *
        (flag (encounter D P n x y z c) * signalCost D (D.run c) P q z) := by
  have hp := conductance_pos D hΛ P U n x y z c
  rw [dampedPair,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_self (abs_nonneg _) one_le_two).trans ?_
  rw [abs_mul,abs_of_nonneg hp]
  by_cases hh : encounter D P n x y z c
  swap; · simp [conductance,hh,flag]
  have he := opposite_pair (encounter_flip D hb hx hy hn hh) hx hy hn hh.1 hh.2 ht hu q
  refine (mul_le_mul_of_nonneg_left he hp).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (conductance_le D hΛ P U n x y z c)
    (by positivity)).trans_eq ?_)
  unfold signalCost
  ring

theorem damped_sum (hb : D.Built) (hΛ : 0 < Λ)
    (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) (ht : 0 < e) (hu : e ≤ 1)
    (U : Finset α) (q : α → ℝ) (n : ℕ) (c : Toss ι) :
    |∑ z, dampedPair D P U q n Λ x y z c| ≤
      intensity D P U n Λ x y c * (e * arcCost (D.run c) P q x y) +
      6*e⁻¹*strengthCap α n Λ * jointSignal D P q n x y c := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ =>
    damped_bound D hb hΛ hx hy hn ht hu U q n z c).trans_eq ?_)
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  rfl

end Mott.Wind.Resolvent
