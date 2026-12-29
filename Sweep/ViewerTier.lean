module

public import Sweep.ViewerTrial

/-! # Current tested against one conditional increment on the matched window -/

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


include hr in
theorem tier_test {f : Root τ M K n m d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hu : separation 0 u + 9*2^l ≤ j) (d' : Axis) :
    A.pairs.eval (fun z => |A.tiers d' l z u| * B.read f z.1) ≤
      (Q.root n).eval (fun y => |Q.currentAt d' l (slid (mirror A.hd B.hd u) y)| * f y) :=
  A.product_bound B hr (fun _ _ _ h => h.wide hu d') hf

theorem space_zero (i : Axis) (z : SampleAt τ L K n m d R) :
    A.spaceView B i z 0 = 0 := by
  unfold spaceView read rise originShift
  simp [mirror_zero,slid,eval_const]

include hr hq in
theorem tier_change (hl : 2^l ≤ M) (hR : 3*j ≤ R) (hu : separation 0 u + 9*2^l ≤ j)
    {o : Site L} (hv : separation 0 v ≤ j) (ho : separation 0 o ≤ j) (d' : Axis) :
    A.pairs.eval (fun z => |A.tiers d' l z u| *
      |A.spaceView B i z v - A.spaceView B i z o|) ≤
        separation v o * (2*scaleFee J l (stressLimit J)) := by
  let e := mirror A.hd B.hd
  let f := fun y => |Q.rise n i (e v) y - Q.rise n i (e o) y|
  refine le_trans ?_ ((A.tier_test B hr (f:=f) (fun _ => abs_nonneg _) hu d').trans ?_)
  · refine eval_mono _ fun z _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [spaceView,spaceView,read,read,← eval_sub]
    exact (B.samples z.1).abs_eval _
  exact (hq.movement hl d' (e u) (e v) (e o)).trans_eq
    (by rw [show separation (e v) (e o) = separation v o from
      mirror_distance A.hd B.hd ho hv hR])

include hr hq in
theorem tier_incline (hl : 2^l ≤ M) (hu : separation 0 u + 9*2^l ≤ j) (d' : Axis) :
    A.pairs.eval (fun z => |A.tiers d' l z u| *
      B.read (fun y => Q.tiltAt n i (slid (mirror A.hd B.hd u) y)) z.1) ≤
      scaleFee J l (stressLimit J) :=
  (A.tier_test B hr (fun _ => Q.incline_nn _ _) hu d').trans (hq.along hl d' _ _)

end Mott.Scene.Trial.Viewer
