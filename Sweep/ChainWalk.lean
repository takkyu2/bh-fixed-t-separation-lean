module

public import Sweep.ChainLong

/-! # Additive displacements of the lazy chain on its covering space -/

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

def walk (K : Matrix X X ℝ) (q : X → ℝ) : ℕ → X → X → (ℝ → ℝ) → ℝ
  | 0, x, y, F => if x = y then F 0 else 0
  | n+1, x, y, F =>
      (walk K q n x y F + ∑ z, K x z * walk K q n z y (fun a => F (q x + a)))/2

theorem walk_const (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (x y : X) :
    walk K q n x y (fun _ => 0) = 0 := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih => simp [walk,ih]

theorem walk_add (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (x y : X) (F G : ℝ → ℝ) :
    walk K q n x y (fun z => F z + G z) = walk K q n x y F + walk K q n x y G := by
  induction n generalizing x F G with
  | zero => simp [walk]; split <;> ring
  | succ n ih =>
    rw [walk,walk,walk,ih]
    simp_rw [ih _ (fun a => F (q x + a)) (fun a => G (q x + a)),mul_add,sum_add_distrib]
    ring

theorem walk_smul (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (x y : X) (c : ℝ) (F : ℝ → ℝ) :
    walk K q n x y (fun z => c * F z) = c * walk K q n x y F := by
  induction n generalizing x F with
  | zero => simp [walk,mul_ite]
  | succ n ih =>
    rw [walk,walk,ih]
    simp_rw [ih _ (fun a => F (q x + a)),mul_left_comm (K x _) c,← mul_sum]
    ring

theorem walk_pos (hk : Markov K) (q : X → ℝ) (n : ℕ) (x y : X) (hp : ∀ a, 0 ≤ F a) :
    0 ≤ walk K q n x y F := by
  induction n generalizing x F with
  | zero => rw [walk]; split; exact hp _; exact le_rfl
  | succ n ih =>
    rw [walk]
    exact div_nonneg (add_nonneg (ih x hp) (sum_nonneg fun z _ =>
      mul_nonneg (hk.1 x z) (ih z (fun a => hp (q x + a))))) zero_le_two

end Sweep.Chain
