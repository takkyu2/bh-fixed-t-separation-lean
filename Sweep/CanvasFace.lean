module

public import Sweep.CanvasFlux

/-! # A surface bound with no dependence on the size of the large torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain Scene Scene.Trial Weighted
open scoped Fin.NatCast
variable {L b k j l R : ℕ} [NeZero L] [NeZero b]
  {T c d e z : ℝ} {u v : Site L} {Ω : Type} {P : Weighted Ω}

variable {A : Ω → Canvas L} {I : Axis → ℕ → Ω → Site L → ℝ}


def faceUnit (j : ℕ) (c : ℝ) := 6 * ((16*c + 2400*(remaining j 0*(8*c))) + 2*(1000*c))

theorem faceUnit_nn (j : ℕ) (hc : 0 ≤ c) : 0 ≤ faceUnit j c := by
  have := remaining_nn j 0
  unfold faceUnit
  positivity

theorem canvas_face (ht : 0 ≤ T) (hc : 0 ≤ c) (hb : 2^k ≤ L)
    (ha : ∀ x ∈ P.dom, (A x).sound)
    (hi : ∀ i, ∀ x ∈ P.dom, I i 0 x = (A x).line i)
    (hd : ∀ i l, I i (l+1) = widen (2^l) (I i l))
    (hp : ∀ i l, l ≤ k → priced P (I i l) (fun x => (A x).F) (64*2^k) (scaleFee j l (4*c)))
    (hs : ∀ v, separation 0 v ≤ 16*2^k → P.eval (fun x => (A x).spread v) ≤ 8*c)
    (hh : ∀ v, separation 0 v ≤ 16*2^k →
      P.eval (fun x => (A x).height v) ≤ 500*c*↑(2^k:ℕ))
    (hu : separation 0 u ≤ 3*2^k) :
    (areaLaw (2^k) u).eval (incoming (fluxMean P A T)) * ↑(2^k:ℕ) ≤ faceUnit j c * T := by
  let w := 16*T*c + 2400*(remaining j 0*(8*T*c)) + 2*(1000*T*c)
  refine (incoming_bound (c:=w) hb hu ?_).trans_eq (by unfold faceUnit w; ring)
  intro i v hv
  exact current_face (show 0 ≤ 8*T*c by positivity) hb (hd i)
    (fun l hl => carrier_price ht (hp i l hl)) i
    (fun x hx => flux_error ht ha (hs x hx) i fun y hy => congrFun (hi i y hy) x)
    (fun x hx => fix_bound ht ha (hh x hx) i) hv

theorem mean_jump (hl : 3 ≤ L) (ht : 0 ≤ T) (ha : ∀ x ∈ P.dom, (A x).sound)
    (he : P.eval (fun x => (A x).defect u) ≤ e) :
    P.eval (fun x => (A x).localCost T u) ≤ incoming (fluxMean P A T) u + 2*T*e := by
  refine (P.eval_mono fun x hx => (A x).jumps hl (ha x hx) ht u).trans ?_
  rw [eval_add,eval_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  simp only [incoming,fluxMean,← eval_sub]
  exact (P.eval_sum univ (fun i x => (A x).flow T i (behind u i) - (A x).flow T i u)).le

end Mott.Spatial
