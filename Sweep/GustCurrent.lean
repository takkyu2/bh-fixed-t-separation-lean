module

public import Sweep.GustPath

/-! # Paired current estimates at any two displaced origins -/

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

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}

variable (U : P.Potential n) {c z : ℝ}

variable {J : Root τ L K n m d → ℝ} {o : Site L}


theorem stress_budget (hc : 1 ≤ c) (hf : (P.root n).eval (P.stress U) ≤ c) :
    (P.root n).eval (P.budgetAt U) ≤ c^2 := by
  refine le_trans ?_ (hf.trans (le_self_pow₀ hc (by decide : 2 ≠ 0)))
  exact eval_mono _ fun y _ => le_add_of_nonneg_left (by positivity)

def scaleFee (j l : ℕ) (c : ℝ) := slopeScale j l * c / (2:ℝ)^l

theorem scaleFee_nn (j l : ℕ) (hc : 0 ≤ c) : 0 ≤ scaleFee j l c :=
  div_nonneg (mul_nonneg (slopeScale_nn _ _) hc) (by positivity)

theorem current_incline (hc : 1 ≤ c) (hf : (P.root n).eval (P.stress U) ≤ c)
    (h : Season a p C m w j) (hp : P.paid n) (hs : P.spectrum p n)
    (ha : P.family C p n) (hl : 2^l ≤ L) (i : Axis) (o v : Site L) :
    (P.root n).eval (fun y => |P.currentAt i l (slid o y)| * P.incline U (slid v y)) ≤
      scaleFee j l c := by
  rw [P.carry U,scaleFee,le_div_iff₀ (by positivity)]
  have he := P.price_shift (P.budgetAt_nn U) (zero_le_one.trans hc) (slopeScale_nn j l)
    (P.stress_budget U hc hf) (P.joint h hp hs ha hl i (v-o))
  simpa only [Nat.cast_pow,Nat.cast_ofNat,incline] using he

theorem mixed_mean (hf : (P.root n).eval (P.stress U) ≤ c) (u v : Site L) :
    (P.root n).eval (fun y => |(P.load (slid u y):ℝ)| * P.incline U (slid v y)) ≤
      2*c+1 := by
  simp only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  refine ((P.root n).eval_mono fun y _ =>
    P.mixed_cap U zero_lt_one (slid u y) (slid v y)).trans ?_
  simp only [one_pow,div_one,eval_add,P.slide_eval,Weighted.const_eval _ (P.normal _)]
  linarith only [hf]

end Mott.Scene.Trial
