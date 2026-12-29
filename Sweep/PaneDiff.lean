module

public import Sweep.PaneSeries

/-! # Spatial differences commute with the two interior averages -/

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


omit [NeZero L] in
theorem retire_dist (u : Site L) (i : Axis) : separation u (behind u i) ≤ 1 := by
  simpa only [ahead_behind,sep_symm (behind u i) u] using advance_dist (behind u i) i

theorem advance_first (x y : Site L) (i : Axis) :
    ahead (x+y) i = ahead x i + y := by rw [advance_add,add_advance]

theorem retire_first (x y : Site L) (i : Axis) :
    behind (x+y) i = behind x i + y := by
  rw [← behind_ahead (behind x i + y) i,advance_first,ahead_behind]

omit [NeZero b] in
theorem smooth_retire (b : ℕ) (i : Axis) (u : Site L) (f : Site L → ℝ) :
    smooth b (fun x => f (behind x i)) u = smooth b f (behind u i) :=
  Weighted.eval_congr _ fun _ _ => by simp only [retire_first]

omit [NeZero b] in
theorem smooth_advance (b : ℕ) (i : Axis) (u : Site L) (f : Site L → ℝ) :
    smooth b (fun x => f (ahead x i)) u = smooth b f (ahead u i) :=
  Weighted.eval_congr _ fun _ _ => by simp only [advance_first]

omit [NeZero b] in
theorem smooth_sub (b : ℕ) (u : Site L) (f g : Site L → ℝ) :
    smooth b (fun x => f x - g x) u = smooth b f u - smooth b g u :=
  Weighted.eval_sub _ (fun y => f (u + offset L y)) (fun y => g (u + offset L y))

theorem forward_flux {g p : Site L → ℝ} (i : Axis) (hb : b ≤ L)
    (h : ∀ x, separation u x ≤ 3*b → |f x - g x - (p (ahead x i)-p x)| ≤ c)
    (h₁ : |smooth b g u| ≤ z) (h₂ : ∀ x, separation u x ≤ 3*b+1 → |p x| ≤ d*b) :
    |smooth b f u| ≤ c + z + 2*d := by
  have he := smooth_abs hb h
  rw [smooth_sub,smooth_sub,smooth_sub,smooth_advance] at he
  have h₃ : |smooth b p (ahead u i) - smooth b p u| ≤ 2*d := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (NeZero.pos b) : (0:ℝ) < b)
    exact (face_price hb i h₂).trans_eq (mul_assoc _ _ _).symm
  rw [abs_le] at he h₁ h₃ ⊢
  constructor <;> linarith only [he.1,he.2,h₁.1,h₁.2,h₃.1,h₃.2]

end Mott.Spatial
