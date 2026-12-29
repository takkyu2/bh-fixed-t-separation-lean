module

public import Sweep.WaveStep

/-! # Pairing an increment of a test function against a shifted current -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {J F H G : Root τ L K n m d → ℝ} {z c δ : ℝ}


def tame (F H : Root τ L K n m d → ℝ) :=
  (∀ x, 0 ≤ H x) ∧
    ∀ x : Scene τ L K n m d, ∀ u v, separation u v ≤ 1 →
    (F (u,x) - F (v,x))^2 ≤ P.weight (u,x)*H (u,x) + P.weight (v,x)*H (v,x)

def pair (J F : Root τ L K n m d → ℝ) := (P.root n).eval fun x => J x * F x

def against (J F : Root τ L K n m d → ℝ) (v : Site L) := P.pair J (fun x => F (slid v x))

omit [DecidableEq τ] in
theorem move_test (J F : Root τ L K n m d → ℝ) (v : Site L) :
    P.pair (fun x => J (slid v x)) F = P.against J F (-v) := by
  have he := P.shifted (fun x => J x * F (slid (-v) x)) v
  simpa only [pair,slid,against,add_neg_cancel_right] using he

omit [DecidableEq τ] in
theorem pair_zero (J F : Root τ L K n m d → ℝ) : P.against J F 0 = P.pair J F := by
  simp only [against,slid,add_zero]

theorem split_step {a b c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : (a-b)^2 ≤ c + d) :
    |e*a - e*b| ≤ |e| * (Real.sqrt c + Real.sqrt d) := by
  rw [← mul_sub,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,add_sq,Real.sq_sqrt hc,Real.sq_sqrt hd]
  exact h.trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)

omit [NeZero b] in
theorem price_shift (h : ∀ x, 0 ≤ H x) (hb : 0 ≤ c) (hd : 0 ≤ δ)
    (hp : (P.root n).eval H ≤ c^2) (hh : P.pairedPower J u * (b:ℝ)^2 ≤ δ^2) :
    (P.root n).eval (fun x => |J x| * Real.sqrt (P.weight (slid u x) * H (slid u x))) *
      b ≤ δ*c := by
  let V := fun x => |J x| * Real.sqrt (P.weight (slid u x))
  let T := fun x => Real.sqrt (H (slid u x))
  have he (x) : |J x| * Real.sqrt (P.weight (slid u x)*H (slid u x)) = V x*T x := by
    rw [Real.sqrt_mul (P.weight_nn _),← mul_assoc]
  have hx : (P.root n).eval (fun x => V x ^ 2) = P.pairedPower J u := by
    simp only [V,mul_pow,sq_abs,Real.sq_sqrt (P.weight_nn _),pairedPower]
  have hy : (P.root n).eval (fun x => T x ^ 2) ≤ c^2 := by
    simp only [T,Real.sq_sqrt (h _)]
    exact (P.shifted H u).trans_le hp
  simp only [he]
  refine le_of_sq_le_sq ?_ (mul_nonneg hd hb)
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_right ((P.root n).cauchy V T) (sq_nonneg _)).trans ?_
  rw [hx,mul_right_comm]
  exact mul_le_mul hh hy (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _) (sq_nonneg _)

end Mott.Scene.Trial
