module

public import Sweep.CubeBound

/-! # A local approximation may be signed and may have a spatial mean square error -/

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

open Sweep.Current Sweep.Bose

omit [NeZero L] in
theorem fourier_scale (c : ℝ) (f : Site L → ℝ) (k : Site L) :
    fourier (fun x => c * f x) k = (c:ℂ) * fourier f k := by
  simp only [fourier,Sweep.Current.spectrum,Complex.ofReal_mul,mul_sum,mul_left_comm (c:ℂ)]

theorem band_affine (s : ℝ) (f : Site L → ℝ) (c b : ℝ) :
    bandPower s (fun x => c * f x - b) = c^2 * bandPower s f := by
  rw [band_center s (fun x => c * f x) b]
  simp only [bandPower,fourier_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,← mul_sum,mul_div_assoc]

include hh hz hv hv' hd ha hw hb in
theorem filled_approx (hp : P.total = 1) (hu : Reads P d U) (hs : Separate P d U)
    (hc : ∀ x, ((grand H h).paired P).eval (U x) = ((grand H h).paired P).eval (U 0))
    {s : ℝ} (hs' : 6 * (a:ℝ) ≤ s)
    (T : FilmBag L K n m × I → Site L → ℝ) (c b : ℝ) :
    let Z := (filled H h).paired P
    Z.eval (fun z => bandPower s (T z)) ≤
      8 * c^2 * ((L^3:ℕ):ℝ) * Real.sqrt (cubeCost m d R a (elapsed n m t)) +
      2 * Z.eval (fun z => ∑ x, (T z x - (c*U x z - b))^2) := by
  intro Z
  have ht := Z.eval_mono fun z _ => band_difference s (T z) (fun x => c*U x z - b)
  simp_rw [band_affine s (fun x => U x _) c b] at ht
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,Weighted.eval_mul] at ht
  have h₁ := filled_band H hd hh hz hv hv' ha hw hb hp hu hs hc hs'
  refine ht.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (sq_nonneg c))
    zero_le_two).trans_eq (by ring)

end Mott.Spatial
