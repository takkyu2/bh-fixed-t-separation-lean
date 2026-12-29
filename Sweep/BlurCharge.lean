module

public import Sweep.BlurTrial

/-! # A finite inequality for the second moment of the averaged current -/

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

set_option exponentiation.threshold 2500000

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}


theorem charge (hb : b ≤ L) {R : ℝ} (hr : R^2 ≤ b) (i : Axis) (n : ℕ) :
    (b:ℝ)^2 * (P.root n).eval (fun x => broad b (P.field i) x ^ 2) ≤
      13 * ((P.law n).eval (low R) / (L:ℝ)^3) +
      2197/b * (P.root n).eval (fun x => (P.field i x)^2) := by
  rw [P.mean,P.mean,← Weighted.eval_div,← Weighted.eval_mul,← Weighted.eval_mul,
    ← Weighted.eval_mul,← Weighted.eval_add]
  refine Weighted.eval_mono _ fun x _ => ?_
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (P.physical_power hb hr i x) (by positivity)

end Mott.Scene.Trial
