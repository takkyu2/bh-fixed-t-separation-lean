module

public import Sweep.MarginGrand

/-! # Transferring bounded local observations from one canonical torus to another -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags Book Catalogue
variable {R J L M K n m d : ℕ} [NeZero L] [NeZero M] [NeZero K] {τ : Type}
  {hl : width R ≤ L} {hm : width R ≤ M} {hk : 2 ≤ K} {cal : Calendar τ m d}
  {f : Survey R K n m → ℝ} {u : Site L} {h h' r t : ℝ}

variable (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
  (H' : Dilute (cubicGraph M) K n m (cubicRates M r) t)
  (hh : |h| ≤ 1/8) (hh' : |h'| ≤ 1/8)
  (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
  (hz' : chargeMean (cubicGraph M) K n m (cubicRates M r) t h' = 0)
  (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1)

variable (hv : largeEnough m (elapsed n m t) (rootVol L))
  (hv' : largeEnough m (elapsed n m t) (rootVol M))


def marginCost (m R J a : ℕ) (β : ℝ) :=
  2 * Real.sqrt (cubeCost m R J a β) + 2 * (margin m β * pairSlack m R J)

include hh hz hf hv in
theorem read_sector (hk : 2 ≤ K) (cal : Calendar τ m d) (hd : R ≤ J)
    {a : ℕ} (ha : 0 < a) (hw : width (2*J+1) ≤ L) (hb : 2*width (3*a+R) ≤ L) :
    |(filled H h).eval (meanOn hl hk cal f 0) - (grand H h).eval (meanOn hl hk cal f 0)| ≤
      Real.sqrt (cubeCost m R J a (elapsed n m t)) :=
  Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    exact observe_change H hd hh hz hv (rootVol_sq _) ha hw hb hl hk cal hf)

include hh hh' hz hz' hf hv hv' in
theorem read_filled (hk : 2 ≤ K) (cal : Calendar τ m d) (hd : R ≤ J)
    {a : ℕ} (ha : 0 < a) (hw : width (2*J+1) ≤ L) (hb : 2*width (3*a+R) ≤ L)
    (hw' : width (2*J+1) ≤ M) (hb' : 2*width (3*a+R) ≤ M) :
    |(filled H h).eval (meanOn hl hk cal f 0) -
      (filled H' h').eval (meanOn hm hk cal f 0)| ≤ marginCost m R J a (elapsed n m t) := by
  have hd' : width R ≤ width J := by unfold width; omega
  have hj : width J ≤ width (2*J+1) := by unfold width; omega
  have ha₀ := read_sector (hl := hl) H hh hz hf hv hk cal hd ha hw hb
  have hb₀ := read_compare H H' hh hh' hz hz' hf hd' (hj.trans hw) (hj.trans hw') hk cal
  have hc₀ := read_sector (hl := hm) H' hh' hz' hf hv' hk cal hd ha hw' hb'
  rw [abs_sub_comm] at hc₀
  refine (abs_sub_le _ _ _).trans ((add_le_add ha₀
    ((abs_sub_le _ _ _).trans (add_le_add hb₀ hc₀))).trans_eq ?_)
  unfold marginCost
  ring

end Mott.Spatial
