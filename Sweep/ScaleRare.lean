module

public import Sweep.ScaleTail

/-! # The normalized exceptional term is bounded independently of the canonical mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Scale
set_option synthInstance.maxSize 512


open Atlas Atlas.Stack Mott.Patch Wind.Resolvent Sweep.Chain
open Schedule (Moderate)
variable {e z u g H L m N M κ : ℕ} {ℓ : Layout H}
set_option exponentiation.threshold 4096

variable {ε A : ℝ}

private theorem product_bound {X V B G N S P Y D : ℝ} (ha : 48000 ≤ A)
    (hx : Bound A X 10) (hv : Bound A V 1) (hb : Bound A B 1)
    (hg : Bound A (A^24 * G) 0) (hn : Bound A N 1) (hs : Bound A (A^24 * S) 0)
    (hd : Bound A D 3) (hp : Bound A (A^24 * P) 0) (hy : Bound A Y 6) :
    X * (V * (B * (B * (1*G))) + N*S + V * (B * (D*G)) + 48000 * P * Y) ≤ 1 := by
  have h : 2 ≤ A := by linarith
  have ht := hx.mul (((((hv.mul hb).mul (hb.mul hg)).add (hn.mul hs) h).add
    ((hv.mul hb).mul (hd.mul hg)) h).add (((Bound.one (by norm_num) ha).mul hp).mul hy) h)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < A^24)
  rw [mul_one]
  exact le_trans (le_of_eq (by ring)) (ht.weaken (by linarith) (by decide : _ ≤ 24)).2

theorem short_fee {J F : ℕ} {η : ℝ} (hc : Climb ℓ g u z L)
    (ha : A = (L:ℝ)^12) (ha' : 48000 ≤ A)
    (hcost : Catalogue.comparison ≤ A) (hexp : Real.exp 1 ≤ A)
    (hm : ((m+1:ℕ):ℝ) ≤ A) (hj : J ≤ L)
    (hε : 0 < ε) (hε' : ε ≤ 1/1024)
    (he : 0 < η) (hu : η ≤ 1/2) (hr : 1/η ≤ (L:ℝ)^3)
    (hf : (threshold z:ℝ) ≤ η * F) :
    MeshLaw.fullFee ℓ ε η L m J F (threshold z) ≤ 1 := by
  have h : 2 ≤ A := by linarith
  have hl : 1 ≤ (L:ℝ) := hc.origin
  have hv : (L:ℝ)^3 ≤ A := ha.symm ▸ pow_le_pow_right₀ hl (by decide : 3 ≤ 12)
  have hn : ((↑(J*L^3:ℕ)):ℝ) ≤ A := by
    rw [Nat.cast_mul,Nat.cast_pow,ha]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity :
      (0:ℝ) ≤ (L:ℝ)^3)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hl (by decide)
  have hh : A ≤ (2:ℝ)^depth z := by rw [ha]; exact_mod_cast hc.high
  have hd : Bound A (Wind.price L) 3 :=
    ((Bound.one zero_le_two h).mul (Bound.one Catalogue.comparison_pos.le hcost)).mul
      (Bound.one (sq_nonneg _) ((pow_le_pow_right₀ hl (by decide : 2 ≤ 3)).trans hv))
  have hg : Bound A (A^24 * (ε^3)^(2^ℓ.n)) 0 := by
    rw [show 2^ℓ.n = depth z from hc.cap]
    exact canopy_tail (by linarith) hh hε.le hε'
  have hy := peak_bound h hexp hm (by simpa only [Nat.cast_pow] using hv :
    ((L^3:ℕ):ℝ) ≤ A) Catalogue.comparison_pos.le hcost
  exact product_bound ha' (exceptional h hn he hu (hr.trans hv)) (Bound.one (by positivity) hv)
    (Bound.one (Nat.cast_nonneg _) ((tile_budget hc).trans hv)) hg
    (Bound.one (Nat.cast_nonneg _) hn) (spray_tail (by linarith) hh hf) hd
    (peak_tail (by linarith) hh) hy

end Mott.Wind.Scale
