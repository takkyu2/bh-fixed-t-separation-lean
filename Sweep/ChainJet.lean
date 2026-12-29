module

public import Sweep.ChainAppend

/-! # First variation and exact cyclic average of a closed walk -/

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

def first (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) :=
  Matrix.of fun x y => walk K q n x y (fun a => a)

def mark (K : Matrix X X ℝ) (q : X → ℝ) :=
  Matrix.of fun x y => q x / 2 * K x y

variable [DecidableEq X]

theorem first_succ (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) :
    first K q (n+1) = slow K * first K q n + mark K q * slow K^n := by
  ext x y
  have ht := slow_apply K (fun z => first K q n z y) x
  change (slow K * first K q n) x y = _ at ht
  rw [Matrix.add_apply,ht]
  have hh (z) : walk K q n z y (fun a => q x + a) =
      q x * (slow K ^ n) z y + first K q n z y := by
    rw [walk_add K q n z y (fun _ => q x) (fun a => a),walk_value]
    rfl
  rw [first,Matrix.of_apply,walk]
  simp_rw [hh]
  simp only [first,Matrix.of_apply,mul_add,sum_add_distrib,mulVec,dotProduct,
    Matrix.mul_apply,mark,mul_assoc,mul_left_comm (K x _) (q x),← mul_sum]
  ring

theorem first_one (K : Matrix X X ℝ) (q : X → ℝ) : first K q 1 = mark K q := by
  have he : first K q 0 = 0 := by ext; simp [first,walk]
  rw [first_succ,he,mul_zero,pow_zero,mul_one,zero_add]

theorem first_trace (K : Matrix X X ℝ) (q : X → ℝ) (n m : ℕ) :
    trace (first K q (n+1) * slow K ^ m) =
      (n+1:ℝ) * trace (mark K q * slow K ^ (n+m)) := by
  induction n generalizing m with
  | zero => simp [first_one]
  | succ n ih =>
    rw [first_succ,add_mul,trace_add,mul_assoc (slow K),trace_mul_comm (slow K),
      mul_assoc,← pow_succ,ih,mul_assoc,← pow_add,Nat.succ_add,← Nat.add_assoc]
    push_cast
    ring

theorem first_identity (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) :
    (∑ x, walk K q (n+1) x x (fun a => a)) =
      (n+1:ℝ)/2 * ∑ x, q x * (K * slow K ^ n) x x := by
  have ht := first_trace K q n 0
  rw [pow_zero,mul_one,Nat.add_zero] at ht
  simp only [trace,diag_apply,first,mark,Matrix.mul_apply,Matrix.of_apply,mul_assoc,
    ← mul_sum] at ht
  rw [ht]
  simp only [Matrix.mul_apply,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  ring_nf

end Sweep.Chain
