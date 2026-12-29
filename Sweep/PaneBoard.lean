module

public import Sweep.PaneDiff

/-! # A double cube with a tunable center and controlled boundary -/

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


def areaLaw (b : ℕ) (u : Site L) : Weighted (Site L) :=
  (unif (Site b × Site b)).push (fun y => u+offset L y.1+offset L y.2)

theorem area_total (u : Site L) : (areaLaw b u).total = 1 := by
  rw [areaLaw,Weighted.push_total,unif_total]

omit [NeZero b] in
theorem area_eval (b : ℕ) (u : Site L) (f : Site L → ℝ) :
    (areaLaw b u).eval f = smooth b (smooth b f) u := by
  rw [areaLaw,Weighted.push_eval,unif_prod]
  rfl

omit [NeZero b] in
theorem area_support (hb : b ≤ L) (hx : v ∈ (areaLaw b u).dom) :
    separation u v ≤ 6*b := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  exact (sep_triangle _ (u+offset L x.1) _).trans ((Nat.add_le_add
    (offset_length hb u x.1) (offset_length hb _ x.2)).trans (by omega))

omit [NeZero b] in
theorem area_slide (b : ℕ) (f : Site L → ℝ) (u v : Site L) :
    (areaLaw b u).eval (fun x => f (x+v)) = (areaLaw b (u+v)).eval f := by
  rw [areaLaw,areaLaw,Weighted.push_eval,Weighted.push_eval]
  exact Weighted.eval_congr _ fun _ _ => by congr 1; abel

theorem back_flux (hb : b ≤ L) (hu : separation 0 u ≤ 3*b) (i : Axis)
    (h : ∀ x, separation 0 x ≤ 12*b → |smooth b f x| ≤ c) :
    (areaLaw b u).eval (fun x => f (behind x i) - f x) * b ≤ 2*c := by
  rw [area_eval]
  have he : smooth b (fun x => f (behind x i) - f x) =
      fun y => smooth b f (behind y i) - smooth b f y := by
    funext y
    rw [smooth_sub,smooth_retire]
  rw [he,smooth_sub,smooth_retire]
  have ht (x : Site L) (hx : separation (behind u i) x ≤ 3*b+1) : |smooth b f x| ≤ c := by
    have h₁ := (sep_triangle 0 u _).trans (Nat.add_le_add hu (retire_dist u i))
    have hp := NeZero.pos b
    exact h _ ((sep_triangle _ (behind u i) _).trans (by omega))
  have hh := face_price hb i ht
  rw [ahead_behind,abs_sub_comm] at hh
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans hh

end Mott.Spatial
