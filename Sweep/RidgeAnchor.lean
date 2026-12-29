module

public import Sweep.RidgeSlot

/-! # The difference of two anchor observables subtracts an exact coboundary -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {P : Matrix X X ℝ} {l h k : ℕ} {F G : X → X → X → ℝ}

def anchor (P : Matrix X X ℝ) (V : X → X → ℝ) (n j : ℕ) :=
  twoPoint P j (n-j) (fun x y => V y x)

theorem anchor_end (P : Matrix X X ℝ) (V : X → X → ℝ) (n : ℕ) :
    anchor P V n 0 = anchor P V n n := by
  simp [anchor,twoPoint,Matrix.one_apply,ite_mul,mul_ite]

theorem slot_variation (K : Matrix X X ℝ) (q : X → ℝ) (j h k : ℕ) :
    slot (slow K) j k (fun x _ z => first K q h x z) =
      h * rooted K q (j+h+k-1) := by
  rw [slot_fixed]
  cases h with
  | zero => simp [insertion,first,walk]
  | succ h =>
    have ht := first_trace K q h (k+j)
    rw [show j + (h+1) + k - 1 = h + (k+j) by omega]
    simp only [trace,diag_apply,Matrix.mul_apply] at ht
    rw [insertion,ht,rooted,Nat.cast_succ]
    simp only [Matrix.mul_apply,mark,Matrix.of_apply,mul_assoc,← mul_sum]
    congr 1
    rw [sum_div]
    exact sum_congr rfl fun x _ => by ring

def corrected (K : Matrix X X ℝ) (q : X → ℝ) (V : X → X → ℝ) (h : ℕ) (x y z : X) :=
  first K q h x z - (V y z - V y x) * (slow K ^ h) x z

theorem slot_corrected (K : Matrix X X ℝ) (q : X → ℝ) (V : X → X → ℝ)
    (j h k : ℕ) :
    slot (slow K) j k (corrected K q V h) =
      h * rooted K q (j+h+k-1) -
        (anchor (slow K) V (j+h+k) (j+h) - anchor (slow K) V (j+h+k) j) := by
  unfold corrected
  simp only [sub_mul]
  rw [slot_sub _ _ _ (fun x _ z => first K q h x z),slot_variation,
    slot_sub _ _ _ (fun x y z => V y z * (slow K ^ h) x z)
      (fun x y z => V y x * (slow K ^ h) x z),
    slot_last _ _ _ _ (fun x y => V y x),slot_pair _ _ _ _ (fun x y => V y x),
    anchor,anchor,show j+h+k-j = h+k by omega,show j+h+k-(j+h) = k by omega]

end Sweep.Chain
