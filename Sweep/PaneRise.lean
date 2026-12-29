module

public import Sweep.PaneDual

/-! # Dyadic increments for a product averaged over an interior cube -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Patch
open scoped Fin.NatCast
variable {L b R j k l : ℕ} [NeZero L] [NeZero b]
  {u v : Site L} {c z d : ℝ} {f : Site L → ℝ}

open Scene Scene.Trial Weighted
variable {Ω : Type} {P : Weighted Ω} {J H : Ω → Site L → ℝ} {a : ℕ} [NeZero a]

variable {J' : Ω → Site L → ℝ} {I : ℕ → Ω → Site L → ℝ}


def widen (a : ℕ) [NeZero a] (J : Ω → Site L → ℝ) (x : Ω) (u : Site L) :=
  (unif Corners).eval (fun y => J x (u+Scene.increment a L y))

theorem widen_product (a : ℕ) [NeZero a] (b : ℕ) :
    smooth b (productAt P (widen a J) H) u =
    (unif Corners).eval fun y =>
      smooth b (productAt P (fun x t => J x (t+Scene.increment a L y)) H) u := by
  rw [← smooth_of_eval (unif Corners) (fun y => productAt P (fun x t => J x (t+Scene.increment a L y)) H)]
  apply congrArg (fun f => smooth b f u)
  funext t
  unfold productAt widen
  simp only [← eval_right]
  exact P.eval_swap _ _

theorem priced.widen (h : priced P J H (64*b) c) (hc : 0 ≤ c)
    (ha : 2*a ≤ b) (hb : b ≤ L) (hu : separation 0 u ≤ 12*b) :
    |smooth b (productAt P J H) u -
      smooth b (productAt P (Spatial.widen a J) H) u| ≤ 2400*((a:ℝ)*c) := by
  rw [widen_product,← (unif Corners).const_eval (unif_total _)
    (smooth b (productAt P J H) u),← eval_sub]
  exact (unif Corners).abs_upper (unif_total _) fun y _ =>
    h.shift (a:=a) hc (by omega) hb hu (increment_length (ha.trans hb) y)

theorem price_cancel (l j : ℕ) (c : ℝ) :
    ((2^l:ℕ):ℝ) * scaleFee j l c = slopeScale j l * c := by
  rw [Nat.cast_pow,Nat.cast_ofNat,scaleFee,mul_div_cancel₀ _ (by positivity)]

end Mott.Spatial
