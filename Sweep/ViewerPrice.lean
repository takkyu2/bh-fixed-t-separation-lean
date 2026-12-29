module

public import Sweep.ViewerTier

/-! # Two conditional increments meet the multiscale price bound -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial.Viewer
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {W : Weighted (Spatial.Survey R K n m)}

variable (A : Viewer P W j t) (B : Viewer Q W j t)
  {z : Spatial.Survey R K n m} {l₀ : SampleAt τ L K n m d R} {c e ε δ T : ℝ}

variable (hr : j+t^8000+5 ≤ R) (hx : l₀ ∈ A.pairs.dom)

variable {p C J : ℕ} {v₀ g : ℝ}
  (hp : P.audited p C J v₀ g n i) (hq : Q.audited p C J v₀ g n i)


theorem fits (A : Viewer P W j t) (h : k ≤ R) : k ≤ L := by
  have := A.hd
  unfold width at this
  omega

include hr hp hq in
theorem price (hR : 3*j ≤ R) (hk : 100*2^k ≤ j) (d' : Axis) (h : l ≤ k) :
    priced A.pairs (A.tiers d' l) (fun z => (A.diffView B i z).F)
      (64*2^k) (scaleFee J l (4*stressLimit J)) := by
  refine ⟨fun z _ => ?_,?_⟩
  · change A.spaceView A i z 0 - A.spaceView B i z 0 = 0
    rw [A.space_zero,A.space_zero,sub_zero]
  intro u v o hu hv ho
  have hl := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h
  have h₀ : 2^l ≤ R := by omega
  have h₁ : separation 0 u + 9*2^l ≤ j := by omega
  have h₂ : separation 0 v ≤ j := by omega
  have h₃ : separation 0 o ≤ j := by omega
  have he := add_le_add (A.tier_change A hr hp (A.fits h₀) hR h₁ h₂ h₃ d')
    (A.tier_change B hr hq (B.fits h₀) hR h₁ h₂ h₃ d')
  rw [← eval_add] at he
  refine le_trans ?_ (he.trans_eq (by unfold scaleFee; ring))
  refine eval_mono _ fun z _ => ?_
  change |A.tiers d' l z u| * |(A.spaceView A i z v - A.spaceView B i z v) -
    (A.spaceView A i z o - A.spaceView B i z o)| ≤ _
  rw [← mul_add,sub_sub_sub_comm]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [sub_zero,zero_sub,abs_neg] using
      abs_sub_le (A.spaceView A i z v - A.spaceView A i z o) 0
        (A.spaceView B i z v - A.spaceView B i z o)) (abs_nonneg _)

end Mott.Scene.Trial.Viewer
