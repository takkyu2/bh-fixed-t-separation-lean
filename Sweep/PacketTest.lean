module

public import Sweep.PacketRoot

/-! # Linearity and size of the return functional for a bounded signal -/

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

variable {ι : Type}

omit [DecidableEq X] [Fintype X] in
theorem mark_combination (K : Matrix X X ℝ) (A : Finset ι) (a : ι → ℝ) (u : ι → X → ℝ) :
    mark K (fun x => ∑ i ∈ A, a i * u i x) = ∑ i ∈ A, a i • mark K (u i) := by
  ext x y
  simp only [mark,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sum_div,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem first_combination (K : Matrix X X ℝ) (A : Finset ι) (a : ι → ℝ)
    (u : ι → X → ℝ) (n : ℕ) :
    first K (fun x => ∑ i ∈ A, a i * u i x) n = ∑ i ∈ A, a i • first K (u i) n := by
  induction n with
  | zero =>
    have he (v : X → ℝ) : first K v 0 = 0 := by ext; simp [first,walk]
    simp [he]
  | succ n ih =>
    simp only [first_succ,ih,mark_combination,mul_sum,sum_mul,Matrix.mul_smul,
      Matrix.smul_mul,smul_add,sum_add_distrib]

theorem reading_combination (K : Matrix X X ℝ) (d : ℝ) (A : Finset ι)
    (a : ι → ℝ) (u : ι → X → ℝ) (n : ℕ) (x : X) :
    reading K d n (fun z => ∑ i ∈ A, a i * u i z) x =
      ∑ i ∈ A, a i * reading K d n (u i) x := by
  simp only [reading,first_combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem reading_size (hk : Markov K) (hq : ∀ x, |q x| ≤ 1) (hd : 1/2 ≤ d) (he : d < 1)
    (n : ℕ) (x : X) : |reading K d n q x| ≤ n := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp))
  intro j _
  have hm := (jet_size hk hq (j+1) x x).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    ((hk.slow_markov.pow _).le_one _ _))
  rw [Nat.cast_succ] at hm
  rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < (j:ℝ)+1),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (stages_abs hd he j)).trans hm

end Sweep.Chain
