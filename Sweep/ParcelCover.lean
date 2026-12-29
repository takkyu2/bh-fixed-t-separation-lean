module

public import Sweep.ParcelDot

/-! # A positive partial tiling of the torus and its overlap with the global mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)
variable {X Y Z : Point} {d c s : ℕ}
open scoped Fin.NatCast

theorem sparse_zero (hd : d ≤ L) : sparse (boxLaw L d 0) (1/(d:ℝ)^3) := by
  have hu (X : Point) (hX : X ∈ tiles d 0) : coords (wrap L X) = X := by
    rw [tiles_cube] at hX
    apply coords_wrap
    intro i
    apply lt_of_lt_of_le _ hd
    simpa using (cube_mem.mp hX i).2
  intro x
  rw [point,boxLaw_eval]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases he : ∃ y ∈ tiles d 0, x = wrap L y
  · obtain ⟨y,hy,rfl⟩ := he
    rw [sum_eq_single_of_mem y hy,flag_one rfl]
    intro z hz hn
    exact flag_zero fun e => hn (by rw [← hu z hz,← e,hu _ hy])
  push Not at he
  rw [sum_eq_zero (fun y hy => flag_zero (he y hy))]
  exact zero_le_one

omit [NeZero L] in
theorem cover_ratio (hs : 0 < s) (hc : 0 < c) (hl : L ≤ s * (c+1)) :
    ((L^3:ℕ):ℝ) * (1/((s*c:ℕ):ℝ)^3) ≤ 1 + 7/(c:ℝ) := by
  have hn : (1:ℝ) ≤ c := Nat.one_le_cast.mpr hc
  have hw : (L:ℝ) ≤ s*((c:ℝ)+1) := by exact_mod_cast hl
  rw [Nat.cast_pow,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hw 3)
    (by positivity : 0 ≤ 1/((s:ℝ)*c)^3)).trans ?_
  have ht : ((c:ℝ)+1)^3 ≤ (c:ℝ)^3 + 7*c^2 := by nlinarith
  rw [mul_pow,mul_pow]
  have he : (0:ℝ) < s := by positivity
  field_simp
  nlinarith

open Tip

theorem global_dot (hs : 0 < s) (hc : 0 < c) (hl : s*c ≤ L) (hh : L ≤ s*(c+1))
    (ha : A.total = 1) :
    P.law.eval (fun q => dot q A (boxLaw L (s*c) 0)) ≤
      P.law.eval (fun q => gramMass q.2) + 7/(c:ℝ) := by
  refine (P.law.eval_mono fun q _ => dot_small q A (sparse_zero hl)).trans ?_
  rw [Weighted.eval_mul,link_mean P ha]
  have hp := P.law.eval_nonneg fun q _ => (gram_unit q.2).1
  have hw := P.law.eval_upper P.total fun q _ => (gram_unit q.2).2
  refine (mul_le_mul_of_nonneg_right (cover_ratio hs hc hh) hp).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hw)

end Mott.Profile
