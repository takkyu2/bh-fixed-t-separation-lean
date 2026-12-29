module

public import Sweep.SampleVariance
public import Sweep.TagMean
public import Sweep.TagLimit

/-! # Factorial moments at unit filling, uniformly in the kinetic mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ}
  {x y : Site L}


theorem restore_factors {V a b c f X Y : ℝ} (hv : 0 < V) (hf : 0 ≤ f) (hf' : f ≤ a)
    (hc : 0 ≤ c) (h : Y ≤ X^2 + V^2*b^2*c) :
    f^2 * Y / V^2 - (f * X / V)^2 ≤ a^2*b^2*c := by
  rw [div_pow,mul_pow,← sub_div,div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg f)
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf hf' 2)
    (show 0 ≤ b^2*c*V^2 by positivity)
  linarith only [hh,hs]

def totalError (L m d R j : ℕ) (r β ε : ℝ) :=
  Real.exp (β*j)^2 * allowance j r β ^ 2 * pairCost m L d R j β ε

variable [NeZero L] [NeZero K]

set_option maxHeartbeats 1500000 in
theorem mesh_variance (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hr : 0 ≤ r) (hl : width (2*R+1) ≤ L) (hd : d ≤ R)
    (hk : k+1+(k+1) ≤ L^3) (hK : 2 ≤ K) (hlK : L^3 ≤ K)
    (hs : sized L m (elapsed n m t) ε) (he : Real.exp (-(R:ℝ)) ≤ ε)
    (ht : t = w / (n+1:ℕ)) :
    offShare (cubicMesh L (m+1) (n+1) r 0 w) (k+1) -
      share (cubicMesh L (m+1) (n+1) r 0 w) (k+1) ^ 2 ≤
      totalError L m d R (k+1) r (elapsed n m t) ε := by
  have hl' : width R ≤ L := by unfold width at *; omega
  obtain ⟨h,hh,hz⟩ := H.center hK
  have hw : ((m+1:ℕ):ℝ) * w = elapsed n m t := by rw [ht,elapsed_eq]
  have hf : field (k+1+(k+1)) (elapsed n m t) h =
      field (k+1) (elapsed n m t) h ^ 2 := by
    unfold field
    rw [Nat.cast_add,mul_add,Real.exp_add,sq]
  have hb : 0 ≤ elapsed n m t := by linarith only [H.beta]
  rw [mesh_same L _ _ _ h,cubicMesh,
    offShare_marked (B := cubicRates L r) (site_card L).symm hk hlK
      (supported_traffic (fun _ => r)) H.diag,
    share_marked (B := cubicRates L r) (site_card L).symm (show k+1 ≤ L^3 by omega) hlK
      (supported_traffic (fun _ => r)) H.diag,hw,← ht,hf]
  have hv : 0 < ((L^3:ℕ):ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) 3)
  exact restore_factors hv (Real.exp_pos _).le (field_le hb hh (k+1))
    (pairCost_nn _ _ _ _ _ _ ((Real.exp_pos _).le.trans he))
    (tag_variance H hr hl' hd hh hz he hs hl k)

end Mott.Tags

