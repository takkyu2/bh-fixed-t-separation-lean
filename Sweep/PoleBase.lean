module

public import Sweep.PoleForm

/-! # Bounds for the spatial representative in the variational pairing -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable (U : P.Potential n)


theorem base_tame : P.tame (P.baseValue U) (P.budgetAt U) := by
  refine ⟨P.budgetAt_nn U,?_⟩
  intro x u v huv
  by_cases hx : P.regular x
  · have he := (P.charts x hx).edge (P.markov x) (P.base_read U hx) huv
    simp only [budgetAt,hx,↓reduceIte]
    exact he
  simp [baseValue,budgetAt,hx]

theorem budgetAt_sum :
    (P.root n).eval (P.budgetAt U) ≤ pathPrice * P.dissipation U := by
  rw [P.mean,dissipation,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun x _ => ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases hx : P.regular x
  · simp only [budgetAt,hx,↓reduceIte]
    exact (P.charts x hx).budget (P.markov x) _
  simp only [budgetAt,hx,↓reduceIte,sum_const_zero]
  exact mul_nonneg pathPrice_pos ((P.markov x).energy_pos _)

omit [NeZero L] [NeZero K] [Fintype τ] [DecidableEq τ] in
theorem size_coverage :
    (width P.A.t:ℝ)^3 ≤ marks L := by
  have hn := (width_le (Nat.le_succ _)).trans (Wide.span_width P.hi.five le_rfl)
  have hh := P.hi.count
  rw [P.hi.cutoff] at hh
  rw [← Nat.cast_pow]
  refine Nat.cast_le.mpr ((Nat.pow_le_pow_left hn _).trans ?_)
  rw [← pow_mul]
  exact (P.hi.bounded (by decide : 3*3 ≤ 1000)).trans hh

theorem base_square :
    (P.root n).eval (fun z => P.baseValue U z ^ 2) ≤ marks L * P.mass U := by
  rw [P.mean,mass,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun x _ => ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases hx : P.regular x
  · have hw := (width_le (Nat.le_succ _)).trans (P.space_for le_rfl)
    exact ((P.charts x hx).square (P.base_read U hx) (fun _ => P.radius_le _) hw).trans
      (mul_le_mul_of_nonneg_right P.size_coverage (square_pos _))
  simp only [baseValue,hx,↓reduceDIte,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sum_const_zero]
  exact mul_nonneg (by positivity) (square_pos _)

end Mott.Scene.Trial
