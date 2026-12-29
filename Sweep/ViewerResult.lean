module

public import Sweep.ViewerEnergy

/-! # The conditional work difference is the response of the potential difference -/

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


def gapAt (i : Axis) (b : ℕ) (u : Site L) (z : SampleAt τ L K n m d R) :=
  A.via A (P.revenue n i b) u z - A.via B (Q.revenue n i b) u z

include hr hx in
theorem one_read [NeZero b] (hu : separation 0 u + 9*b ≤ j) (i : Axis) :
    A.via B (Q.revenue n i b) u l₀ =
      (B.samples l₀.1).eval (fun y =>
        windowPart (P.site l₀.2.2) (P.drive l₀.2.2 i) l₀.2.1 u b
          (P.bring Q A.hd B.hd j t l₀.2 i y)
          (Q.rise n i (mirror A.hd B.hd u) y)) - P.rebate n i u l₀.2 := by
  have he := B.unit_mass (A.includes hx).1
  refine Eq.trans ?_ (show _ = _ from
    (eval_sub (B.samples l₀.1) (fun y =>
      windowPart (P.site l₀.2.2) (P.drive l₀.2.2 i) l₀.2.1 u b
        (P.bring Q A.hd B.hd j t l₀.2 i y)
        (Q.rise n i (mirror A.hd B.hd u) y)) (fun _ => P.rebate n i u l₀.2)).trans
        (by rw [const_eval _ he]))
  refine eval_congr _ fun y hy => ?_
  have h := A.comparable B hr hx hy
  exact congrArg₂ (· - ·) (h.task hu i).symm (h.rebate (by omega : separation 0 u ≤ j) i).symm

include hr hx in
theorem read_gap [NeZero b] (hu : separation 0 u + 9*b ≤ j) (i : Axis) :
    A.gapAt B i b u l₀ = (A.diffView B i l₀).response i b u := by
  rw [gapAt,A.one_read A hr hx hu,A.one_read B hr hx hu,sub_sub_sub_cancel_right]
  exact (window_difference (A.samples l₀.1) (B.samples l₀.1) (P.site l₀.2.2)
    (P.drive l₀.2.2 i) l₀.2.1 u b
    (P.bring P A.hd A.hd j t l₀.2 i) (P.bring Q A.hd B.hd j t l₀.2 i)
    (P.rise n i (mirror A.hd A.hd u)) (Q.rise n i (mirror A.hd B.hd u))).symm

include hp hq in
theorem gap_loses [NeZero b] (hb : b ≤ L) (hb' : b ≤ M) (hc : 0 < c) (u : Site L) (ε : ℝ) :
    A.pairs.loses (A.gapAt B i b u) ε (2*losses b (stressLimit J) c ε) := by
  rw [two_mul]
  exact (A.loses_read A (P.revenue_loses hp.stress hc hb _ ε)).sub
    (A.loses_read B (Q.revenue_loses hq.stress hc hb' _ ε))

end Mott.Scene.Trial.Viewer
