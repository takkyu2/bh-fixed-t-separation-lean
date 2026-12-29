module

public import Sweep.BlurRegime

/-! # Using the local proxy on both the original and auxiliary tori -/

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


omit [NeZero L] [NeZero M] in
theorem smaller (T : Trial cal s r w a M K) (ha : P.access C n) (hm : M ≤ L) :
    T.access C n :=
  fun N _ h₁ h₂ => ha N h₁ (h₂.trans hm)

include hg in
theorem nearby (ha : P.access C n) (hp : P.paid n) (ht : j ≤ t) (hb : b ≤ t^10000000)
    (hl : staging t ≤ L) (i : Axis) :
    P.size b t (n:=n)
      (fun x => P.field i x - preview (depth t) ((depth t)^200) i x) ≤ proxyCost j := by
  have h := hg.spectra.increase ht
  exact P.proxy_size ha hp i (hg.cut.increase
    (ht.trans (Nat.le_self_pow (by decide : 100000 ≠ 0) _))) hg.fourth (h.depth_fits hl)
      (h.size_fits hb)

theorem test_compare (T : Trial cal s r w a M K) (h : Wide p C m w D k)
    (hj : j^8000+5+9*b ≤ k^6006)
    (hl : k^100000 ≤ L) (hm : k^100000 ≤ M) (i : Axis) (n : ℕ)
    (hu : u^2*(b^2*t) ≤ k^1000) :
    P.size b t (n:=n) (preview j u i) ≤ T.size b t (n:=n) (preview j u i) + 8 :=
  P.size_compare T (F:=fun _ _ => preview j u i) (b:=b) (u:=u) (t:=t) (n:=n)
    (R:=j^8000+5) (preview_read (j:=j) le_rfl u i) h hj hl hm
    (fun _ _ x => preview_bounded j u i x) hu

set_option maxHeartbeats 300000 in
include hg in
theorem local_compare (T : Trial cal s r w a M K)
    (ht : j ≤ t) (hb : b ≤ t^10000000)
    (hl : staging t ≤ L) (hm : staging t ≤ M) (i : Axis) (n : ℕ) :
    P.size b t (n:=n) (preview (depth t) ((depth t)^200) i) ≤
    T.size b t (n:=n) (preview (depth t) ((depth t)^200) i) + 8 := by
  have h := hg.spectra.increase ht
  exact P.test_compare T (j:=depth t) (b:=b) (t:=t) (u:=(depth t)^200) h.slack_grows
    (h.radius_fits hb) (h.slack_fits.trans hl) (h.slack_fits.trans hm) i n (h.amount_fits hb)

end Mott.Scene.Trial
