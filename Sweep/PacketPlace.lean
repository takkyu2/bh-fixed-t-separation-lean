module

public import Sweep.PacketRoot

/-! # No test value beyond the return radius can influence a fixed rooted reading -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}


variable {p : X → ℝ}

omit [NeZero L] in
theorem UnitRange.first_local (hs : UnitRange K s) (hk : Markov K)
    (hh : ∀ z, Mott.separation (s x) (s z) ≤ n → u z = v z) (y : X) :
    first K u n x y = first K v n x y := by
  induction n generalizing x with
  | zero => simp [first,walk]
  | succ n ih =>
    rw [first_succ,first_succ,Matrix.add_apply,Matrix.add_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Matrix.mul_apply,Matrix.mul_apply]
      refine sum_congr rfl fun z _ => ?_
      rcases (hk.slow_markov.1 x z).eq_or_lt with he | he
      · rw [← he,zero_mul,zero_mul]
      have hz : Mott.separation (s x) (s z) ≤ 1 := hs.lazy x z he
      exact congrArg (slow K x z * ·) (ih fun w hw => hh w
        ((sep_triangle _ (s z) _).trans (by omega)))
    · simp only [Matrix.mul_apply,mark,Matrix.of_apply,
        hh x (by rw [sep_self]; omega)]

omit [NeZero L] in
theorem UnitRange.reading_local (hs : UnitRange K s) (hk : Markov K)
    (hh : ∀ z, Mott.separation (s x) (s z) ≤ n → u z = v z) (d : ℝ) :
    reading K d n u x = reading K d n v x := by
  refine sum_congr rfl fun j hj => congrArg (stages d j / (j+1) * ·) ?_
  exact hs.first_local hk (fun z hz => hh z (hz.trans (mem_range.mp hj))) x

end Sweep.Chain
