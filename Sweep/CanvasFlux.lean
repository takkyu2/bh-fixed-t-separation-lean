module

public import Sweep.Canvas

/-! # Bounds for the mean flux on a class of matched samples -/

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


def fluxMean (P : Weighted Ω) (A : Ω → Canvas L) (T : ℝ) (i : Axis) (u : Site L) :=
  P.eval fun x => (A x).flow T i u
def fixMean (P : Weighted Ω) (A : Ω → Canvas L) (T : ℝ) (i : Axis) (u : Site L) :=
  P.eval fun x => (A x).correction T i u

theorem flux_error (ht : 0 ≤ T) (ha : ∀ x ∈ P.dom, (A x).sound)
    (he : P.eval (fun x => (A x).spread u) ≤ 8*c)
    (i : Axis) (hi : ∀ x ∈ P.dom, I i 0 x u = (A x).line i u) :
    |fluxMean P A T i u - productAt P (I i 0) (fun x => (A x).carrier T) u -
     (fixMean P A T i (ahead u i)-fixMean P A T i u)| ≤ 16*T*c := by
  simp only [fluxMean,productAt,fixMean,← eval_sub]
  refine (P.abs_eval _).trans ((P.eval_mono (g:=fun x => 2*T*(A x).spread u) ?_).trans ?_)
  · intro x hx
    rw [hi x hx]
    exact (A x).change (ha x hx) ht i u
  rw [eval_mul]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*T)).trans_eq (by ring)

omit [NeZero L] in
theorem fix_bound (ht : 0 ≤ T) (ha : ∀ x ∈ P.dom, (A x).sound)
    (he : P.eval (fun x => (A x).height u) ≤ 500*c*↑(2^k:ℕ))
    (i : Axis) : |fixMean P A T i u| ≤ 1000*T*c*↑(2^k:ℕ) := by
  refine (P.abs_eval _).trans ((P.eval_mono (g:=fun x => 2*T*(A x).height u) ?_).trans ?_)
  · exact fun x hx => negative_cost _ _ ((ha x hx).2.2 i) ht _ _
  rw [eval_mul]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*T)).trans_eq (by ring)

theorem carrier_price {J : Ω → Site L → ℝ} (ht : 0 ≤ T)
    (h : priced P J (fun x => (A x).F) R (scaleFee j l (4*c))) :
    priced P J (fun x => (A x).carrier T) R (scaleFee j l (8*T*c)) := by
  refine ⟨fun x hx => by simpa only [Canvas.carrier,h.1 x hx] using huber_zero ht,?_⟩
  intro t v w ht' hv hw
  refine (P.eval_mono (g:=fun x => 2*T*(|J x t| * |(A x).F v-(A x).F w|)) ?_).trans ?_
  · intro x _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (huber_lip ht _ _) (abs_nonneg _)
  rw [eval_mul]
  exact (mul_le_mul_of_nonneg_left (h.2 t v w ht' hv hw)
    (by positivity : 0 ≤ 2*T)).trans_eq (by unfold scaleFee; ring)

end Mott.Spatial
