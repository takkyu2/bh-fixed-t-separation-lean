module

public import Sweep.ViewerResult

/-! # The price of switching the spatial anchor to a nearest slot -/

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

variable {q : ↥(P.bulk l₀.2.2)} {h : ℕ}


def slopeAt (i : Axis) (u : Site L) :=
  A.via B (fun v y => Q.tiltAt n i (slid v y)) u

def toll (i : Axis) (l : ℕ) (u : Site L) (z : SampleAt τ L K n m d R) :=
  |A.tiers i l z u| * (A.slopeAt A i u z + A.slopeAt B i u z)

theorem slope_nn (i : Axis) (u : Site L) (z : SampleAt τ L K n m d R) :
    0 ≤ A.slopeAt B i u z :=
  eval_nonneg _ fun _ _ => Q.incline_nn _ _

theorem toll_nn (i : Axis) (l : ℕ) (u : Site L) (z : SampleAt τ L K n m d R) :
    0 ≤ A.toll B i l u z :=
  mul_nonneg (abs_nonneg _) (add_nonneg (A.slope_nn A _ _ _) (A.slope_nn B _ _ _))

include hr hx in
theorem near (hR : 3*j ≤ R) (hv : nearest (P.site l₀.2.2) (l₀.2.1+u) q)
    (he : separation 0 u + separation (l₀.2.1+u) (P.site l₀.2.2 q) ≤ j) (i : Axis) :
    |A.slotView B i l₀ q - A.spaceView B i l₀ u| ≤ A.slopeAt B i u l₀ := by
  rw [slotView,columnMean,spaceView,read,← eval_sub]
  exact (abs_eval _ _).trans (eval_mono _ fun _ hy =>
    (A.comparable B hr hx hy).nearest_price hR hv he i)

include hx in
theorem local_eq (i : Axis) (l : ℕ) (u : Site L) :
    (A.diffView B i l₀).localLine i (2^l) u = A.tiers i l l₀ u := by
  rw [tiers,currentAt,broad_hop,Canvas.localLine]
  refine eval_congr _ fun w _ => ?_
  have he := P.line_at (A.includes hx).2.1.1 (u+hop L w) i
  rw [show slid (hop L w) (slid u l₀.2) = slid (u+hop L w) l₀.2 by simp [slid,add_assoc],he]
  rfl

end Mott.Scene.Trial.Viewer
