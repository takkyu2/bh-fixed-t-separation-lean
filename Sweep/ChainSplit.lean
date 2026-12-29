module

public import Sweep.ChainDrift

/-! # Exact short and long trace decomposition at a finite time -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

def testTrace (A : Matrix X X ℝ) (q : X → ℂ) := ∑ x, q x * A x x

variable [DecidableEq X]

def shortTrace (K : Matrix X X ℝ) (d : ℝ) (n : ℕ) (q : X → ℂ) :=
  ∑ j ∈ range n, ((rate d ^ (j+1) / 2 : ℝ):ℂ) * testTrace (K * slow K ^ j) q

theorem Renew.sum_steps (h : Renew d K R) (hd : 1/2 ≤ d) (n : ℕ) (q : X → ℂ) :
    testTrace (R-1) q = shortTrace K d n q +
      ((rate d ^ n:ℝ):ℂ) * testTrace ((R-1)*slow K ^ n) q := by
  unfold testTrace shortTrace
  conv_lhs =>
    arg 2; ext x
    rw [h.series hd n,Complex.ofReal_add,mul_add]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_add_distrib,testTrace]
  conv_lhs => lhs; rw [sum_comm]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  exact sum_congr rfl fun _ _ => by ring

theorem test_tail (A R : Matrix X X ℝ) (q : X → ℂ) (d : ℝ) :
    testTrace ((R-1)*A) q = tail R A d q + drift X d * ∑ x, q x := by
  simp only [testTrace,sub_mul,one_mul,Matrix.sub_apply,tail,smooth,Matrix.of_apply,
    Complex.ofReal_sub,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem Renew.split (h : Renew d K R) (hd : 1/2 ≤ d) (n : ℕ) (q : X → ℂ) :
    testTrace (R-1) q - principal X d * (∑ x, q x) - shortTrace K d n q =
      ((rate d ^ n:ℝ):ℂ) * tail R (slow K ^ n) d q +
      ((rate d ^ n * drift X d - principal X d:ℝ):ℂ) * ∑ x, q x := by
  rw [h.sum_steps hd n,test_tail _ _ _ d,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

end Sweep.Chain
