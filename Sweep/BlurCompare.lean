module

public import Sweep.BlurPrice

/-! # Comparison of squared spatial averages against the same bounded local input -/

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
variable {k u R v : ℕ}



omit [DecidableEq τ] in
theorem size_compare (T : Trial cal s r w a M K)
    {F : Field τ K n m d} (hf : ReadsAt R F)
    (h : Wide p C m w D k) (hh : R+9*b ≤ k^6006)
    (hl : k^100000 ≤ L) (hm : k^100000 ≤ M)
    (he : ∀ (H : ℕ) [NeZero H] (x : Root τ H K n m d), |F H x| ≤ u)
    (hc : u^2*(b^2*t) ≤ k^1000) :
    P.size b t (F L) ≤ T.size b t (F M) + 8 := by
  let G : Field τ K n m d := fun N _ x => broad b (F N) x ^ 2
  have hu : ReadsAt (R+9*b) G := by
    intro L M iL iM hl hm x y e
    exact congrArg (· ^ 2) (ReadsAt.broad (b:=b) hf le_rfl hl hm x y e)
  have hx (N : ℕ) [NeZero N] (_hN : width (R+9*b) ≤ N) (x : Root τ N K n m d) :
      |G N x| ≤ (u:ℝ)^2 := by
    unfold G
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (broad_le (he N) x) _
  have ht := eval_cross P.hr P.hw P.hi.fits.small P.hi.fits.upper cal P.two P.side P.capacity
    P.mesh T.hi.fits.small T.hi.fits.upper T.side T.capacity hu (sq_nonneg _) hx
    P.domain T.domain h.base h.steps hh h.cost h.film hl hm
  have hk := h.pos
  have hh' : (u:ℝ)^2*((b:ℝ)^2*t) ≤ (k:ℝ)^1000 := by exact_mod_cast hc
  rw [P.size_eq,T.size_eq,← sub_le_iff_le_add',← sub_mul]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ)^1000)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (le_trans ?_ ht) (by positivity)).trans ?_
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh' (by norm_num)

end Mott.Scene.Trial
