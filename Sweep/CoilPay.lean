module

public import Sweep.RidgeDrift

/-! # An observable on one marked segment of a closed walk -/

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

variable {h H N k : ℕ} {F G W : X → X → ℝ → ℝ} {a e : ℝ}

def sectorSum (K : Matrix X X ℝ) (q : X → ℝ) (h k : ℕ)
    (F : X → X → ℝ → ℝ) :=
  ∑ x, ∑ y, walk K q h x y (F x y) * (slow K ^ k) y x

theorem sector_mono (hk : Markov K) (q : X → ℝ) (h k : ℕ)
    (he : ∀ x y a, F x y a ≤ G x y a) :
    sectorSum K q h k F ≤ sectorSum K q h k G := by
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (walk_mono hk _ _ _ _ (he x y)) ((hk.slow_markov.pow k).1 _ _)

theorem sector_add (K : Matrix X X ℝ) (q : X → ℝ) (h k : ℕ) (F G : X → X → ℝ → ℝ) :
    sectorSum K q h k (fun x y a => F x y a + G x y a) =
      sectorSum K q h k F + sectorSum K q h k G := by
  simp only [sectorSum,walk_add,add_mul,sum_add_distrib]

theorem sector_scale (K : Matrix X X ℝ) (q : X → ℝ) (h k : ℕ) (e : ℝ) (F : X → X → ℝ → ℝ) :
    sectorSum K q h k (fun x y a => e * F x y a) = e * sectorSum K q h k F := by
  simp only [sectorSum,walk_smul,mul_sum,mul_assoc]

theorem sector_fixed (K : Matrix X X ℝ) (q : X → ℝ) (h k : ℕ) (f : X → X → ℝ) :
    sectorSum K q h k (fun x y _ => f x y) =
      ∑ x, ∑ y, f x y * (slow K ^ h) x y * (slow K ^ k) y x := by
  simp only [sectorSum,walk_value]

theorem sector_end (K : Matrix X X ℝ) (q : X → ℝ) (h : ℕ) (F : X → X → ℝ → ℝ) :
    sectorSum K q h 0 F = ∑ x, walk K q h x x (F x x) := by
  simp [sectorSum,Matrix.one_apply]

theorem walk_split_bound (hk : Markov K) (q : X → ℝ) (h k : ℕ)
    (he : ∀ x y z a b, F x z (a+b) ≤ G x y a + W y z b) (x z : X) :
    walk K q (h+k) x z (F x z) ≤
      ∑ y, (walk K q h x y (G x y) * (slow K ^ k) y z +
        (slow K ^ h) x y * walk K q k y z (W y z)) := by
  rw [walk_append]
  refine sum_le_sum fun y _ => (walk_mono hk _ _ _ _ (G := fun a =>
    walk K q k y z (fun b => G x y a + W y z b)) (fun a => walk_mono hk _ _ _ _
      (he x y z a))).trans_eq ?_
  simp only [walk_add,walk_value,mul_comm (G x y _) ((slow K^k) y z),walk_smul]
  ring

end Sweep.Chain
