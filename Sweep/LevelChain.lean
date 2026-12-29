module

public import Sweep.LevelShift

/-! # Bounds for all integer charge shifts with a linear cost -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Weighted
set_option synthInstance.maxSize 512

variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y : Ω → ℝ} {a b v u : ℝ}

theorem integer_steps (f : ℤ → ℝ) {C : ℝ} (h : ∀ k : ℤ, |f (k+1)-f k| ≤ C)
    (k : ℤ) : |f k - f 0| ≤ |(k:ℝ)| * C := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hk : (0:ℝ) ≤ n := Nat.cast_nonneg _
    simp only [Int.cast_natCast,abs_of_nonneg hk] at ih
    simp only [Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_nonneg (add_nonneg hk zero_le_one)]
    exact (abs_sub_le _ (f ↑n) _).trans ((add_le_add (h ↑n) ih).trans_eq (by ring))
  | pred n ih =>
    have hk : (0:ℝ) ≤ n := Nat.cast_nonneg _
    simp only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg hk] at ih
    have ht := h (-(n:ℤ)-1)
    rw [sub_add_cancel,abs_sub_comm] at ht
    simp only [Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one,
      abs_of_nonpos (show -(n:ℝ)-1 ≤ 0 by linarith)]
    exact (abs_sub_le _ (f (-↑n)) _).trans ((add_le_add ht ih).trans_eq (by ring))

theorem Regular.sector_shift (h : P.Regular Q X Y b v a) (hl : 2*b*spread b < v)
    (hv : 1 ≤ v) (hu : 0 < u) (hu' : u^2 = v) (k : ℤ) :
    u * |P.level Q k - P.level Q 0| ≤ |(k:ℝ)| * (slopeCost b * P.level Q 0) := by
  have he (q : ℤ) : |u*P.level Q (q+1) - u*P.level Q q| ≤ slopeCost b * P.level Q 0 := by
    rw [← mul_sub,abs_mul,abs_of_pos hu]
    exact h.slope hl hv hu hu' _
  simpa only [← mul_sub,abs_mul,abs_of_pos hu] using integer_steps (fun j => u*P.level Q j) he k

end Mott.Weighted

