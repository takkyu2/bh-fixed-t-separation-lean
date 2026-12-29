module

public import Sweep.PoleMode

/-! # Cost of lifting the test pairing from the chain to the lattice -/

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


theorem recover_count (hx : P.regular x) (u : Site L) :
    #(univ.filter (fun y => P.site x y = u)) ≤ P.load (u,x) := by
  rw [load,ite_eq_left hx,census,count_site]
  exact card_le_card_of_injOn (fun y : P.bulk x => y.val)
    (fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩) Subtype.val_injective.injOn

theorem lift_point (i : Axis) (z : Root τ L K n m d) :
    |P.density i U z - P.current i z * P.baseValue U z| ≤
      |(P.load z:ℝ)| * Real.sqrt (P.weight z * P.budgetAt U z) := by
  obtain ⟨u,x⟩ := z
  by_cases hx : P.regular x
  · rw [P.current_on x hx i,density,ite_eq_left hx,sum_mul,← sum_sub_distrib]
    let T := univ.filter (fun y => P.site x y = u)
    let c := Real.sqrt (P.weight (u,x) * P.budgetAt U (u,x))
    have he (y : P.bulk x) (hy : y ∈ T) :
        |U x y*P.drive x i y - P.drive x i y * P.baseValue U (u,x)| ≤ c := by
      rw [mul_comm (P.drive x i y),← sub_mul,abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (P.drive_bound x i y)).trans ?_
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,budgetAt,ite_eq_left hx]
      have hh := (P.charts x hx).slot (P.markov x) (P.base_read U hx) y
      rw [(mem_filter.mp hy).2] at hh
      exact hh
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
    rw [sum_const,nsmul_eq_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (P.recover_count hx _)) (Real.sqrt_nonneg _)
  simp [density,current,budgetAt,hx]

theorem lift_error (i : Axis) :
    |P.work i U - P.pair (P.current i) (P.baseValue U)| ≤
    (P.root n).eval (fun z => |(P.load z:ℝ)| * Real.sqrt (P.weight z * P.budgetAt U z)) := by
  rw [work,pair,← Weighted.eval_sub]
  exact ((P.root n).abs_eval _).trans ((P.root n).eval_mono fun z _ => P.lift_point U i z)

end Mott.Scene.Trial
