module

public import Sweep.GustCut

/-! # Applying the window test to the physical spatial representative -/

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

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}

variable (U : P.Potential n) {c z : ℝ}


def originShift (u : Site L) (y : Root τ L K n m d) :=
  P.baseValue U (slid u y) - P.baseValue U y

def slopeCap (c δ : ℝ) := ceilingSlope (4*(1+c)/δ)

theorem slopeCap_nn (hc : 0 ≤ c) (hδ : 0 < δ) : 0 ≤ slopeCap c δ := by
  unfold slopeCap ceilingSlope
  positivity

theorem read_price (h : Panel (P.root n) (record hd) G W)
    (hg : (P.root n).event (fun x => ¬G x) ≤ ε)
    (hc : 0 ≤ c) (hf : (P.root n).eval (P.stress U) ≤ c)
    (hδ : 0 < δ) (h₂ : width D ≤ L) (hk : k ≤ D)
    (hs : j + R + 3*blockSize q ≤ D)
    (hQ : cubeReady m k q L w (slopeCap c δ) δ) (hε : 2*slopeCap c δ*ε ≤ δ)
    (he : P.points (slopeCap c δ) (P.baseValue U) D -
      P.points (slopeCap c δ) (P.baseValue U) k ≤ δ^2) (hu : separation 0 u ≤ j) :
    W.eval (fun z => |(P.partLaw G hd z).eval (P.originShift U u)|) ≤
      j*(5*δ) + 6*blockSize q*(2*(2+c)) := by
  have ht (i : Axis) := P.keep_mean U hf
    (show 0 < 4*(1+c)/δ by positivity) i
  have h₁ : 4*(1+c)/(4*(1+c)/δ) = δ := by field_simp
  have hh := P.conditional_distance h hg (by positivity) (P.mean_north U hf)
    (fun i => (ht i).trans_eq h₁) (slopeCap_nn hc hδ) hδ.le h₂ hk hs hQ hε he hu
  refine le_trans (le_of_eq ?_) hh
  refine W.eval_congr fun z _ => ?_
  unfold originShift
  simp only [imageValue,eval_sub,slid,add_zero,Prod.mk.eta]

end Mott.Scene.Trial
