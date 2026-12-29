module

public import Mott.Regular
public import Mott.StationaryTest

/-! # An L² estimate for weighted level sets from the balance of unobserved slides -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512

variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y f : Ω → ℝ} {b v a : ℝ}

def fluctuation (Q : Ω → ℤ) (X Y : Ω → ℝ) (a : ℝ) (k : ℤ) (u : Ω) :=
  (a-X u) * flag (k < Q u + 1) - (a-Y u) * flag (k < Q u)

theorem slice_identity (k : ℤ)
    (hb : P.eval (fun u => X u * (flag (k < Q u + 1) * f u)) =
      P.eval (fun u => Y u * (flag (k < Q u) * f u))) :
    a * P.eval (fun u => flag (Q u = k) * f u) =
      P.eval (fun u => fluctuation Q X Y a k u * f u) := by
  have hh (u : Ω) : flag (Q u = k) = flag (k < Q u + 1) - flag (k < Q u) := by
    rcases lt_trichotomy (Q u) k with h|h|h
    · rw [flag_zero h.ne,flag_zero (by omega : ¬k < Q u+1),
        flag_zero (by omega : ¬k < Q u),sub_zero]
    · rw [h,flag_one rfl,flag_one (by omega : k < k+1),flag_zero (lt_irrefl k),sub_zero]
    · rw [flag_zero h.ne',flag_one (by omega : k < Q u+1),flag_one h,sub_self]
  calc
    _ = P.eval (fun u => fluctuation Q X Y a k u * f u) +
        (P.eval (fun u => X u * (flag (k < Q u+1) * f u)) -
          P.eval (fun u => Y u * (flag (k < Q u) * f u))) := by
      rw [← eval_mul,← eval_sub,← eval_add]
      exact P.eval_congr fun u _ => by rw [hh,fluctuation]; ring
    _ = _ := by rw [hb,sub_self,add_zero]

theorem fluctuation_le (Q : Ω → ℤ) (X Y : Ω → ℝ) (a : ℝ) (k : ℤ) (u : Ω) :
    fluctuation Q X Y a k u ^ 2 ≤ 2 * scatter Q X Y a u := by
  unfold fluctuation scatter flag
  split <;> split <;> linarith only [sq_nonneg (X u - a + (Y u - a)),
    sq_nonneg (X u - a), sq_nonneg (Y u - a), sq_nonneg (Q u : ℝ)]

theorem slice_bound (k : ℤ)
    (hb : P.eval (fun u => X u * (flag (k < Q u + 1) * f u)) =
      P.eval (fun u => Y u * (flag (k < Q u) * f u)))
    (hm : P.eval (scatter Q X Y a) ≤ b * v^2 * P.total) :
    (a * P.eval (fun u => flag (Q u = k) * f u))^2 ≤
      2 * (b * v^2 * P.total) * P.eval (fun u => f u ^ 2) := by
  rw [slice_identity k hb]
  refine (P.cauchy _ _).trans (mul_le_mul_of_nonneg_right ?_
    (P.eval_nonneg fun _ _ => sq_nonneg _))
  refine (P.eval_mono fun u _ => fluctuation_le Q X Y a k u).trans ?_
  rw [eval_mul]
  exact mul_le_mul_of_nonneg_left hm zero_le_two

end Mott.Weighted
