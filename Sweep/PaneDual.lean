module

public import Sweep.PaneWalk

/-! # Testing a spatially averaged current against a potential anchored at zero -/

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


def productAt (P : Weighted Ω) (J H : Ω → Site L → ℝ) (u : Site L) :=
  P.eval fun x => J x u * H x u

def priced (P : Weighted Ω) (J H : Ω → Site L → ℝ) (R : ℕ) (c : ℝ) :=
  (∀ x ∈ P.dom, H x 0 = 0) ∧
    ∀ u v w : Site L, separation 0 u ≤ R → separation 0 v ≤ R → separation 0 w ≤ R →
      P.eval (fun x => |J x u| * |H x v-H x w|) ≤ separation v w * c

theorem priced.size (h : priced P J H R c) (hc : 0 ≤ c) (hu : separation 0 u ≤ R) :
    |productAt P J H u| ≤ R*c := by
  unfold productAt
  refine (P.abs_eval _).trans (le_trans ?_ ((h.2 u u 0 hu hu (by simp)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((sep_symm _ _).trans_le hu)) hc)))
  exact P.eval_mono fun x hx => by rw [abs_mul,h.1 x hx,sub_zero]

theorem priced.gap (h : priced P J H R c) (hu : separation 0 u ≤ R)
    (hv : separation 0 (u+v) ≤ R) :
    |productAt P J H (u+v) - productAt P (fun x y => J x (y+v)) H u| ≤
      separation 0 v * c := by
  have he : separation (u+v) u = separation 0 v := by
    rw [sep_symm]
    simpa only [add_zero] using distance_plus 0 v u
  rw [productAt,productAt,← eval_sub,← he]
  refine (P.abs_eval _).trans (le_trans ?_ (h.2 _ _ _ hv hv hu))
  exact P.eval_mono fun _ _ => by rw [← mul_sub,abs_mul]

omit [NeZero a] in
theorem priced.shift (h : priced P J H (64*b) c) (hc : 0 ≤ c)
    (ha : a ≤ b) (hb : b ≤ L) (hu : separation 0 u ≤ 12*b) (hv : separation 0 v ≤ 18*a) :
    |smooth b (productAt P J H) u -
      smooth b (productAt P (fun x y => J x (y+v)) H) u| ≤ 2400*((a:ℝ)*c) := by
  have hp : 1 ≤ b := NeZero.pos b
  have hh : |smooth b (productAt P J H) (u+v) - smooth b (productAt P J H) u| * b ≤
      ((18*a:ℕ):ℝ) * (2*(((64*b:ℕ):ℝ)*c)) := by
    refine move_price hb (by positivity) ?_ ?_
    · intro x hx
      exact h.size hc ((sep_triangle _ u _).trans (by omega))
    simpa only [add_zero] using (distance_plus 0 v u).trans_le hv
  rw [abs_sub_comm] at hh
  have h₁ : |smooth b (productAt P J H) u - smooth b (productAt P J H) (u+v)| ≤
      2304*((a:ℝ)*c) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < b)
    exact hh.trans_eq (by push_cast; ring)
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ ?_).trans
    (show 2304*((a:ℝ)*c) + ((18*a:ℕ):ℝ)*c ≤ 2400*((a:ℝ)*c) by
      push_cast; linarith only [mul_nonneg (Nat.cast_nonneg a) hc]))
  rw [← smooth_move,smooth,smooth,← eval_sub]
  refine (unif (Site b)).abs_upper (unif_total _) fun x _ => ?_
  have ht := (sep_triangle _ u _).trans (Nat.add_le_add hu (offset_length hb u x))
  exact (h.gap (u:=u+offset L x) (v:=v) (by omega)
    ((extend_distance _ _).trans (by omega))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) hc)

end Mott.Spatial
