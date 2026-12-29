module

public import Sweep.ChoiceCost

/-! # A signed test with small block variance has small mean absolute fluctuation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}


theorem signed_fluctuation {f : Ω → ℝ} (hp : P.total = 1) (c : ℝ) :
    P.eval (fun x => |f x|) ≤ |P.eval f| + 2 * P.eval (fun x => |f x - c|) := by
  have h₁ : P.eval (fun x => |f x|) ≤ P.eval (fun x => |f x - c|) + |c| := by
    rw [← P.const_eval hp |c|,← eval_add]
    exact P.eval_mono fun x _ => by simpa using abs_sub_le (f x) c 0
  have h₂ := P.abs_eval (fun x => f x - c)
  rw [eval_sub,P.const_eval hp] at h₂
  have h₃ : |c| ≤ |P.eval f - c| + |P.eval f| := by
    rw [abs_sub_comm]
    simpa using abs_sub_le c (P.eval f) 0
  linarith only [h₁,h₂,h₃]

theorem tiny_mean {f : Ω → ℝ} {q : ℕ} (hp : P.total = 1) (hq : 1 ≤ q)
    (he : P.eval (fun x => f x ^ 2) * (q:ℝ)^1000 ≤ 1) :
    P.eval (fun x => |f x|) * (q:ℝ) ≤ 1 := by
  have ha := P.square_mean hp (fun x => |f x|)
  simp only [sq_abs] at ha
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,one_pow]
  exact (mul_le_mul ha (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq) (by decide))
    (sq_nonneg _) (P.eval_nonneg fun _ _ => sq_nonneg _)).trans he

end Mott.Weighted
