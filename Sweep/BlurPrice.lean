module

public import Sweep.BlurClipCost

/-! # Quadratic costs for a current and for its uniformly local approximation -/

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

set_option exponentiation.threshold 5000000

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}


def size (b t : ℕ) (f : Root τ L K n m d → ℝ) :=
  (b:ℝ)^2 * (P.root n).eval (fun x => broad b f x ^ 2) * t

omit [DecidableEq τ] [NeZero b] in
theorem size_eq (b t : ℕ) (f : Root τ L K n m d → ℝ) :
    P.size b t f = (P.root n).eval (fun x => broad b f x ^ 2) * ((b:ℝ)^2*t) := by
  unfold size
  ring

omit [DecidableEq τ] [NeZero b] in
theorem size_triangle (b t : ℕ) (f g : Root τ L K n m d → ℝ) :
    P.size b t f ≤ 2*P.size b t g + 2*P.size b t (fun x => f x - g x) := by
  rw [P.size_eq,P.size_eq,P.size_eq,← mul_assoc (2:ℝ),← mul_assoc (2:ℝ),← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_add]
  refine Weighted.eval_mono _ fun x _ => ?_
  rw [broad_sub]
  linarith only [sq_nonneg (broad b f x - 2*broad b g x)]

omit [DecidableEq τ] [NeZero b] in
theorem size_reverse (b t : ℕ) (f g : Root τ L K n m d → ℝ) :
    P.size b t g ≤ 2*P.size b t f + 2*P.size b t (fun x => f x - g x) := by
  refine (P.size_triangle b t g f).trans_eq ?_
  simp only [size,broad_sub,sub_sq_comm (broad b g _) (broad b f _)]

theorem proxy_size (ha : P.access C n) (hp : P.paid n) (i : Axis)
    (hu : Wide a C m w 5000000 j) (hw : Wide a C m w 600000 h)
    (hj : j^1000 ≤ marks L) (hb : b^2*t ≤ j^400) :
    P.size b t (n:=n) (fun x => P.field i x - preview j (j^200) i x) ≤
      Weighted.tailCap h 4 10 + 12 := by
  rw [P.size_eq]
  have h₁ : (b:ℝ)^2*t ≤ (j:ℝ)^400 := by exact_mod_cast hb
  exact (mul_le_mul (P.broad_sq (b:=b) _) h₁ (by positivity)
    (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _)).trans (P.proxy_billed ha hp i hu hw hj)

end Mott.Scene.Trial
