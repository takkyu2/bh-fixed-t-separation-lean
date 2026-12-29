module

public import Sweep.LegBias
public import Sweep.LegTrim

/-! # The measured signed discrepancy is a long sum squared minus twice all orbit squares -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


namespace Kernel
open Mott.Marks

def signedLong (k : ℕ) (f : Perm L) (a : Label L → ℝ) :=
  ∑ x, a x * Mott.flag (Mott.Long k f x)

def quad (f : Perm L) (a : Label L → ℝ) :=
  ∑ C ∈ cycles f, (∑ x ∈ C, a x)^2

theorem square_long (k : ℕ) (f : Perm L) (a : Label L → ℝ) :
    ∑ x, ∑ y, a x * a y * pairLong k x y f = (signedLong k f a)^2 := by
  rw [signedLong,sq,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_mul_mul_comm]
  by_cases h : Mott.Long k f x <;> simp [pairLong,Mott.flag,h]

theorem square_same (f : Perm L) (a : Label L → ℝ) :
    (∑ x, ∑ y, a x * a y * Mott.flag (f.SameCycle x y)) = quad f a := by
  rw [← Mott.Wind.sum_cycles f (fun x => ∑ y, a x * a y * Mott.flag (f.SameCycle x y))]
  refine sum_congr rfl fun C hc => ?_
  rw [sq,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have hh : Mott.orbit f x = C := (mem_filter.mp (show x ∈
    univ.filter (fun j => Mott.orbit f j = C) from (Mott.Wind.fiber hc).symm ▸ hx)).2
  rw [mul_sum,← hh]
  simp only [Mott.orbit,sum_filter,Mott.flag,mul_ite,mul_one,mul_zero]

theorem measured_quad (hL : 0 < L) (k : ℕ) (f : Perm L) (u : Config L)
    (A : Site L → Site L → ℝ) :
    let a := fun x => A (u x) (u (f x))
    (((L^3:ℕ):ℝ))^2 * signedBias A k u f = (signedLong k f a)^2 - 2 * quad f a := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let a := fun x => A (u x) (u (f x))
  dsimp only
  rw [signedBias,sample_two (by decide : (0:Fin 2) ≠ 1)
    (fun x y => a x * a y * bias k x y f)]
  simp only [Mott.unif_eval,Fintype.card_fin,← sum_div]
  rw [div_div,← sq,mul_div_cancel₀ _ (by positivity : ((L^3:ℕ):ℝ)^2 ≠ 0)]
  rw [← square_long,← square_same,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by rw [bias,mul_sub,mul_left_comm _ (2:ℝ)]

end Kernel
end Sweep
