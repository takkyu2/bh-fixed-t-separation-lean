module

public import Sweep.BlurNearby

/-! # A uniform power bound for spatial averages at fixed temperature -/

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


variable (hg : Regime a p C m w j)


private theorem combine {a b c d e f : ℝ} (h₁ : a ≤ 2*b + 2*c) (h₂ : d ≤ 2*e+2*f)
    (h₃ : b ≤ d+8) (hc : c ≤ proxyCost j) (hf : f ≤ proxyCost j) (he : e ≤ spectrumCost j) :
    a ≤ uniformCost j := by
  unfold uniformCost
  linarith only [h₁,h₂,h₃,hc,hf,he]

set_option maxHeartbeats 800000 in
include hg in
theorem uniform_power (hp : P.paid n) (hs : P.spectrum p n) (hf : P.family C p n)
    (ht : j ≤ t) (h₀ : t^5000000 ≤ b) (hb : b ≤ t^10000000) (hl : b ≤ L) (i : Axis) :
    P.size b t (n:=n) (P.field i) ≤ uniformCost j := by
  have ha := P.access_of_family hf
  have h := hg.spectra.increase ht
  by_cases hu : (Nat.log 2 L)^p ≤ t
  · exact (P.strong_charge hs h.pos hu h₀ hl i (P.field_sq ha hg.second i)).trans
      (spectrum_uniform j)
  have hM : staging t ≤ L := (Nat.pow_le_pow_left (le_of_not_ge hu) _).trans
    (h.small L ((Nat.le_self_pow (by decide : 5000000≠0) t).trans (h₀.trans hl)))
  let : NeZero (staging t) := ⟨(pow_pos h.pos _).ne'⟩
  obtain ⟨T,hT,hS⟩ := hf (staging t) h.large_stage hM
  have hA := P.smaller T ha hM
  have hx : b ≤ staging t :=
    hb.trans (Nat.pow_le_pow_right h.pos (by decide : 10000000 ≤ 250000000000))
  have hy : (Nat.log 2 (staging t))^p ≤ t := h.at_power (by decide)
  have he : T.size b t (n:=n) (T.field i) ≤ spectrumCost j :=
    T.strong_charge hS h.pos hy h₀ hx i (T.field_sq hA hg.second i)
  exact combine (P.size_triangle b t (n:=n) (P.field i) (preview (depth t) ((depth t)^200) i))
    (T.size_reverse b t (n:=n) (T.field i) (preview (depth t) ((depth t)^200) i))
    (P.local_compare hg T ht hb hM le_rfl i n)
    (P.nearby hg ha hp ht hb hM i) (T.nearby hg hA hT ht hb le_rfl i) he

end Mott.Scene.Trial
