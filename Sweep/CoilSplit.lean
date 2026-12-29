module

public import Sweep.CoilPay

/-! # Cyclically shifting the second segment back to the root -/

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

theorem sector_split (hk : Markov K) (q : X → ℝ) (h k n : ℕ)
    (he : ∀ x y z a b, F x z (a+b) ≤ G x y a + W y z b) :
    sectorSum K q (h+k) n F ≤ sectorSum K q h (k+n) G + sectorSum K q k (n+h) W := by
  refine (sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_right (walk_split_bound hk q h k he x z)
      ((hk.slow_markov.pow n).1 z x)).trans_eq ?_
  simp only [sum_mul,add_mul,sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sectorSum,pow_add]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by simp only [Matrix.mul_apply,mul_sum,mul_assoc]
  rw [sectorSum,pow_add,sum_comm]
  refine Eq.trans ?_ (sum_comm (f := fun y z => walk K q k y z (W y z) *
    (slow K ^ n * slow K ^ h) z y)).symm
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun x _ => by ring

def remote (s : X → Site L) (R : ℕ) (x y : X) : ℝ :=
  if R < separation (s x) (s y) then 1 else 0

def excursions (K : Matrix X X ℝ) (s : X → Site L) (R h k : ℕ) :=
  ∑ x, ∑ y, remote s R x y * (slow K ^ h) x y * (slow K ^ k) y x

omit [Fintype X] [NeZero L] [DecidableEq X] in
theorem remote_pos (s : X → Site L) (R : ℕ) (x y : X) : 0 ≤ remote s R x y := by
  unfold remote; split <;> norm_num

omit [NeZero L] in
theorem excursions_pos (hk : Markov K) (s : X → Site L) (R h k : ℕ) :
    0 ≤ excursions K s R h k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (remote_pos _ _ _ _) ((hk.slow_markov.pow h).1 _ _))
    ((hk.slow_markov.pow k).1 _ _)

omit [NeZero L] in
theorem sector_remote (K : Matrix X X ℝ) (q : X → ℝ) (s : X → Site L) (R h k : ℕ) :
    sectorSum K q h k (fun x y _ => remote s R x y) = excursions K s R h k :=
  sector_fixed _ _ _ _ _

end Sweep.Chain
