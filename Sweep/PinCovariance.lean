module

public import Sweep.PinProduct

/-! # Uniform pointwise decorrelation of the distinct-cycle part -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

variable (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ)))


variable [NeZero K] [NeZero L] {c : ℝ}
    (H : Dilute (cubicGraph L) K n m (cubicRates L r) (w/((n+1:ℕ):ℝ)))
    (hh : |h| ≤ 1/8) (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) (w/((n+1:ℕ):ℝ)) h = 0)
    (hp : L^3 ≤ K) (he : Real.exp (-(R:ℝ)) ≤ ε)
    (hs : sized L m (((m+1:ℕ):ℝ)*w) ε)

def rootCost (j : ℕ) (r β : ℝ) := Real.exp (β*j)^2 * allowance j r β ^ 2

theorem rootCost_nn (j : ℕ) (r β : ℝ) : 0 ≤ rootCost j r β := by
  unfold rootCost
  positivity

theorem restore_roots {f a b c d u X Y T : ℝ} (hf : 0 ≤ f) (hf' : f ≤ a)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (ht : T ≤ X * Y + b^2 * (c + d * u)) :
    f^2 * T ≤ f * X * (f * Y) + a^2 * b^2 * c + a^2 * b^2 * d * u := by
  have h₁ := mul_le_mul_of_nonneg_left ht (sq_nonneg f)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf hf' 2)
    (show 0 ≤ b^2 * (c + d * u) by positivity)
  linarith only [h₁,h₂]

include H hh hz hp hs he
set_option maxHeartbeats 700000 in
theorem distinct_bound (hr : 0 ≤ r) (hl : width R ≤ L) (hd : d ≤ R)
    (hk : k+1+(k+1) ≤ L^3) (x y : Site L) :
    let β := ((m+1:ℕ):ℝ)*w
    let E := fun z => P.law.eval (fun q => chosen (k+1) L q z)
    let A := rootCost (k+1) r β
    P.law.eval (distinctAt x y (k+1)) ≤ E x * E y +
      A * tagGap m d (k+1) β ε + A * compareCost m β * flag (separation x y ≤ 2*R+1) := by
  intro β E A
  have hβ := elapsed_eq n m w
  have hb : 0 ≤ β := by
    have ht := H.beta
    rw [hβ] at ht
    unfold β; linarith
  have hf : field (k+1+(k+1)) β h = field (k+1) β h ^ 2 := by
    unfold field
    rw [Nat.cast_add,mul_add,Real.exp_add,sq]
  have ht := root_variance H hr hl hd hh hz he (by rw [hβ]; exact hs) k x y
  dsimp only at ht
  rw [hβ] at ht
  have he' : 0 ≤ ε := (Real.exp_pos _).le.trans he
  have hc := compareCost_pos m β
  have hg : 0 ≤ tagGap m d (k+1) β ε := add_nonneg (by positivity) (mismatch_nn _ _ _ _ he')
  have hk' : k+1 ≤ L^3 := by omega
  unfold E
  rw [distinct_law P x y hk hp h,chosen_law P x hk' hp h,chosen_law P y hk' hp h,hf]
  exact restore_roots (Real.exp_pos _).le (field_le hb hh _) hg hc.le (flag_nonneg _) ht

end Mott.Tags
