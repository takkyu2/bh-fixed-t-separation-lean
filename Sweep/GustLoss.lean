module

public import Sweep.GustCurrent

/-! # Uniform integrability under arbitrary fractional deletion -/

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

variable {A : Root τ L K n m d → ℝ}
  (hf : (P.root n).eval (P.stress U) ≤ c)
  (ha : ∀ y ∈ (P.root n).dom, A y ∈ Set.Icc (0:ℝ) 1)
  (he : (P.root n).eval A ≤ ε) (hz : 0 < z)


def deleteRate (c z ε : ℝ) := 2*c/z+z^3*ε

theorem deleteRate_nn (hc : 0 ≤ c) (hz : 0 < z) (hε : 0 ≤ ε) : 0 ≤ deleteRate c z ε := by
  unfold deleteRate
  positivity

include hf ha he hz in
theorem deleted_mix (u v : Site L) :
    (P.root n).eval (fun y => |A y * (P.load (slid u y):ℝ)| * P.incline U (slid v y)) ≤
      deleteRate c z ε := by
  have hh : (P.root n).eval (fun y => (P.stress U (slid u y) + P.stress U (slid v y))/z) ≤
      2*c/z := by
    rw [eval_div,eval_add,P.slide_eval,P.slide_eval,two_mul]
    exact div_le_div_of_nonneg_right (add_le_add hf hf) hz.le
  refine le_trans ?_ (add_le_add hh (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ z^3)))
  rw [← eval_mul,← eval_add]
  refine eval_mono _ fun y hy => ?_
  have hh := ha y hy
  rw [abs_of_nonneg (mul_nonneg hh.1 (by positivity)),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (P.mixed_cap U hz _ _) hh.1).trans ?_
  rw [mul_add,mul_comm (A y) (z^3)]
  exact add_le_add (mul_le_of_le_one_left (div_nonneg (add_nonneg
    (P.stress_nn U _) (P.stress_nn U _)) hz.le) hh.2) le_rfl

include hf ha he hz in
theorem deleted_count (u : Site L) :
    (P.root n).eval (fun y => A y * (P.load (slid u y):ℝ)) ≤ c/z+z*ε := by
  have hh : (P.root n).eval (fun y => P.stress U (slid u y)/z) ≤ c/z := by
    rw [eval_div,P.slide_eval]
    exact div_le_div_of_nonneg_right hf hz.le
  refine le_trans ?_ (add_le_add hh (mul_le_mul_of_nonneg_left he hz.le))
  rw [← eval_mul,← eval_add]
  refine eval_mono _ fun y hy => ?_
  have hh := ha y hy
  have hx : (P.load (slid u y):ℝ) ≤ P.stress U (slid u y)/z+z := by
    obtain hl|hl := le_total (P.load (slid u y):ℝ) 1
    · have hi := P.stress_one U (slid u y)
      rw [← sub_le_iff_le_add,le_div_iff₀ hz]
      linarith only [hi,mul_le_mul_of_nonneg_right hl hz.le,sq_nonneg (z-1/2)]
    have hi := (pow_le_pow_right₀ hl (by decide : 2 ≤ 8)).trans (P.count_stress U (slid u y))
    rw [← sub_le_iff_le_add,le_div_iff₀ hz]
    linarith only [hi,sq_nonneg ((P.load (slid u y):ℝ)-z),sq_nonneg z,
      sq_nonneg (P.load (slid u y):ℝ)]
  refine (mul_le_mul_of_nonneg_left hx hh.1).trans ?_
  rw [mul_add,mul_comm (A y) z]
  exact add_le_add (mul_le_of_le_one_left (div_nonneg (P.stress_nn U _) hz.le) hh.2) le_rfl

end Mott.Scene.Trial
