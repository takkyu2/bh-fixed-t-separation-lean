module

public import Sweep.CanvasFace

/-! # Energy of clipped discrepancies in translated central cubes -/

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

theorem canvas_bound (hl : 3 ≤ L) (ht : 0 ≤ T) (hc : 0 ≤ c) (hb : 2^k ≤ L)
    (ha : ∀ x ∈ P.dom, (A x).sound)
    (hi : ∀ i, ∀ x ∈ P.dom, I i 0 x = (A x).line i)
    (hd : ∀ i l, I i (l+1) = widen (2^l) (I i l))
    (hp : ∀ i l, l ≤ k → priced P (I i l) (fun x => (A x).F) (64*2^k) (scaleFee j l (4*c)))
    (hs : ∀ v, separation 0 v ≤ 16*2^k → P.eval (fun x => (A x).spread v) ≤ 8*c)
    (hh : ∀ v, separation 0 v ≤ 16*2^k →
      P.eval (fun x => (A x).height v) ≤ 500*c*↑(2^k:ℕ))
    (he : ∀ v, separation 0 v ≤ 9*2^k → P.eval (fun x => (A x).defect v) ≤ e)
    (hu : separation 0 u ≤ 3*2^k) :
    (areaLaw (2^k) u).eval (fun v => P.eval (fun x => (A x).localCost T v)) ≤
      faceUnit j c * T / ↑(2^k:ℕ) + 2*T*e := by
  have ha₁ (v) (hv : v ∈ (areaLaw (2^k) u).dom) :=
    mean_jump hl ht ha (he v ((sep_triangle _ u _).trans
      ((Nat.add_le_add hu (area_support hb hv)).trans (by omega))))
  refine ((areaLaw (2^k) u).eval_mono ha₁).trans ?_
  rw [eval_add,const_eval _ (area_total _)]
  exact add_le_add (by
    rw [le_div_iff₀ (by positivity)]
    exact canvas_face ht hc hb ha hi hd hp hs hh hu) le_rfl

end Mott.Spatial
