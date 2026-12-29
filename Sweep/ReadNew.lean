module

public import Sweep.ReadOrigin

/-! # Local film observations under the exact canonical law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}

variable [NeZero L] {r t h : ℝ} {f : Survey R K n m → ℝ}
  (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
open Catalogue
variable {a J : ℕ} {v : ℝ} (hj : R ≤ J) (hh : |h| ≤ 1/8)
  (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
  (hv : largeEnough m (elapsed n m t) v) (hv' : v^2 = Fintype.card (Site L))
  (ha : 0 < a) (hw : width (2*J+1) ≤ L) (hb : 2 * width (3*a+R) ≤ L)


include hj hh hz hv hv' ha hw hb in
theorem observe_change (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) :
    ((filled H h).eval (meanOn hl hk cal f 0) -
      (grand H h).eval (meanOn hl hk cal f 0))^2 ≤ cubeCost m R J a (elapsed n m t) := by
  refine filled_change H hj hh hz hv hv' ha hw hb (unif_total _)
    (observe_reads (n := n) hl hk cal hf) (observe_sep hl hk cal f) _ ?_
  intro x
  rw [filled_origin H hl hk cal f h x,grand_origin H hl hk cal f h x,
    Weighted.paired_eval,Weighted.paired_eval]
  rfl

def recordPower (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (f : Survey R K n m → ℝ) (c b s : ℝ) (P : FilmBag L K n m) :=
  (unif (Noise L K n m)).eval fun ξ =>
    bandPower s (fun x => c * observe hl hk cal f x (P,ξ) - b)

include hj hh hz hv hv' ha hw hb in
theorem record_bound (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) (c b : ℝ) {s : ℝ} (hs : 6 * (a:ℝ) ≤ s) :
    (filled H h).eval (recordPower hl hk cal f c b s) ≤
      c^2 * (4 * ((L^3:ℕ):ℝ) * Real.sqrt (cubeCost m R J a (elapsed n m t))) := by
  have he := filled_band H hj hh hz hv hv' ha hw hb (unif_total _)
    (observe_reads hl hk cal hf) (observe_sep hl hk cal f)
    (grand_origin H hl hk cal f h) hs
  rw [Weighted.paired_eval] at he
  unfold recordPower
  simp only [band_affine s (fun x => observe hl hk cal f x _) c b,Weighted.eval_mul]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end Mott.Spatial
