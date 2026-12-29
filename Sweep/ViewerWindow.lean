module

public import Sweep.ViewerCompare

/-! # One finite-box inequality in terms of the two conditional anchor displacements -/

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


def anchorTest (i : Axis) (k : ℕ) (e : ℝ) :=
  ∀ v : Site L, separation 0 v ≤ 9*2^k → W.eval (fun z => |A.read (P.rise n i v) z|) ≤ e

theorem anchor_size (hk : 9*2^k ≤ R) (hA : A.anchorTest i k e) (hB : B.anchorTest i k e)
    (hu : separation 0 u ≤ 9*2^k) :
    A.pairs.eval (fun z => |(A.diffView B i z).F u|) ≤ 2*e := by
  have he (U : Site L) := A.recover (fun z => |A.read (P.rise n i U) z|)
  have he' (U : Site M) := A.recover (fun z => |B.read (Q.rise n i U) z|)
  rw [two_mul]
  refine (eval_mono _ fun z _ =>
    abs_sub (A.spaceView A i z u) (A.spaceView B i z u)).trans ?_
  rw [eval_add]
  exact add_le_add
    ((he _).trans_le (hA _ ((mirror_length A.hd A.hd (hu.trans hk)).trans_le hu)))
    ((he' _).trans_le (hB _ ((mirror_length A.hd B.hd (hu.trans hk)).trans_le hu)))

include hr hp hq in
theorem result (hR : 3*j ≤ R) (hk : 100*2^k ≤ j)
    (hw : width (Spatial.reach (2^l) h) ≤ 2^k)
    (hh : 0 < h) (hd : 0 < δ) (ht : 0 < T) (hc : 0 < c) (he : 0 ≤ e)
    (ha : A.anchorTest i k e) (hb : B.anchorTest i k e)
    (hw' : 1-W.total ≤ ε)
    (hs : Spatial.risk (2^l) h δ T (stressLimit J) (2*e) (surfaceRate J k L M T) ≤ ε) :
    |Sweep.I v₀ g i L/L - Sweep.I v₀ g i M/M| ≤ comparisonRate J l h L M δ c ε := by
  have h₀ := stressLimit_one J
  obtain ⟨u,hu,hc'⟩ := select_center (M:=2^k) (b:=2^l) (h:=h)
    (A:=A.diffView B i) (H:=A.sizes) (P:=A.pairs)
    (A.fits (by omega)) hw hh hd ht (zero_le_one.trans h₀) (by positivity : 0 ≤ 2*e)
    (surface_nn J k L M ht.le) (fun z _ => A.sound B i z)
    (fun v _ => A.load_mean B hp.stress v)
    (fun v hv => A.spread_cost B hr (hv.trans (by omega)) hp.stress hq.stress h₀)
    (fun v hv => A.anchor_size B (by omega) ha hb hv)
    (fun v hv => A.surface B hr hp hq hR hk ht.le hv)
  unfold width Spatial.reach at hw
  exact A.comparison B hr hp hq hR (u:=u) (by omega) (by omega) hc hd.le hw' (hc'.trans hs)

end Mott.Scene.Trial.Viewer
