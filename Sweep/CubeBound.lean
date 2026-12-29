module

public import Sweep.CubePower

/-! # Expected nonzero low-frequency mass of a normalized local observable -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Catalogue Tags
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ} {x y : Site L}
variable [NeZero K] [NeZero L]
  {f g : Finset (Film (Site L) K n m) → ℝ}
  (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
  (hl : width d ≤ L) (hd : d ≤ R) (hh : |h| ≤ 1/8)


variable {I : Type} {P : Weighted I} {U : Site L → FilmBag L K n m × I → ℝ}
variable {v : ℝ} (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
  (hv : largeEnough m (elapsed n m t) v) (hv' : v^2 = Fintype.card (Site L))
  {a : ℕ} (ha : 0 < a) (hw : width (2*R+1) ≤ L) (hb : 2 * width (3*a+d) ≤ L)

include hh hz hv hv' hd ha hw hb in
theorem filled_band (hp : P.total = 1) (hu : Reads P d U) (hs : Separate P d U)
    (hc : ∀ x, ((grand H h).paired P).eval (U x) = ((grand H h).paired P).eval (U 0))
    {s : ℝ} (hs' : 6 * (a:ℝ) ≤ s) :
    ((filled H h).paired P).eval (fun z => bandPower s (fun x => U x z)) ≤
      4 * ((L^3:ℕ):ℝ) * Real.sqrt (cubeCost m d R a (elapsed n m t)) := by
  let W := (grand H h).paired P
  let Z := (filled H h).paired P
  let F := fun z x => U x z - W.eval (U x)
  have hx (z) : bandPower s (fun x => U x z) ≤ 4 * ∑ x, smooth a (F z) x ^ 2 := by
    have he := band_smooth ha (by unfold width at hb; omega : a ≤ L) hs' (F z)
    have hd' : F z = (fun x => U x z - W.eval (U 0)) :=
      funext fun x => congrArg (U x z - ·) (hc x)
    rw [hd',band_center] at he
    rw [hd']
    exact he
  have ht := Z.eval_mono fun z _ => hx z
  rw [Weighted.eval_mul,Weighted.eval_sum] at ht
  have hv₀ (x : Site L) : Z.eval (fun z => smooth a (F z) x ^ 2) ≤
      Real.sqrt (cubeCost m d R a (elapsed n m t)) :=
    Real.le_sqrt_of_sq_le (filled_smooth H hd hh hz hv hv' ha hw hb hp hu hs x)
  refine ht.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hv₀ x)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
  rw [sum_const,card_univ,site_card,nsmul_eq_mul,mul_assoc]

end Mott.Spatial
