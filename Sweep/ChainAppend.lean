module

public import Sweep.ChainWalk

/-! # Splitting a lifted walk at any two deterministic lengths -/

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

theorem walk_mono (hk : Markov K) (q : X → ℝ) (n : ℕ) (x y : X) (h : ∀ a, F a ≤ G a) :
    walk K q n x y F ≤ walk K q n x y G := by
  have ht := walk_pos hk q n x y (F := fun a => G a - F a) (fun a => sub_nonneg.mpr (h a))
  have hh := walk_add K q n x y F (fun a => G a - F a)
  simp only [add_sub_cancel] at hh
  exact (le_add_of_nonneg_right ht).trans_eq hh.symm

theorem walk_append (K : Matrix X X ℝ) (q : X → ℝ) (n m : ℕ) (x y : X) (F : ℝ → ℝ) :
    walk K q (n+m) x y F = ∑ z, walk K q n x z (fun a =>
      walk K q m z y (fun b => F (a+b))) := by
  induction n generalizing x F with
  | zero => simp [walk]
  | succ n ih =>
    rw [Nat.succ_add,walk,ih]
    simp only [walk,ih,← sum_div,sum_add_distrib,mul_sum,add_assoc]
    congr 2
    exact sum_comm

variable [DecidableEq X]

theorem walk_mass (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (x y : X) :
    walk K q n x y (fun _ => 1) = (slow K ^ n) x y := by
  induction n generalizing x with
  | zero => simp [walk,Matrix.one_apply]
  | succ n ih =>
    rw [walk,pow_succ']
    simp only [ih]
    exact (slow_apply K (fun z => (slow K ^ n) z y) x).symm

theorem walk_value (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (x y : X) (c : ℝ) :
    walk K q n x y (fun _ => c) = c * (slow K ^ n) x y := by
  simpa only [mul_one,walk_mass] using walk_smul K q n x y c (fun _ => 1)

end Sweep.Chain
