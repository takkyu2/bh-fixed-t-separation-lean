module

public import Sweep.ParcelTranslate

/-! # A uniform displacement bound by overlap of mesoscopic tilings -/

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

def fromBox (P : MeshLaw (L^3) J (cubicRates L r) b t)
    (s : ℕ) (A : Weighted (Site L)) (X : Point) :=
  P.law.eval (fun q => gap q (boxLaw L s X) A)

theorem fromBox_nonneg (s : ℕ) (A : Weighted (Site L)) (X : Point) :
    0 ≤ fromBox P s A X := P.law.eval_nonneg fun _ _ => gap_pos _ _ _

theorem fromBox_cost (s : ℕ) (A : Weighted (Site L)) (X Y : Point) :
    dist P s X Y ≤ 2*(fromBox P s A X + fromBox P s A Y) := by
  simp only [dist,fromBox,← P.law.eval_add,← P.law.eval_mul]
  exact P.law.eval_mono fun q _ => (triangle q _ A _).trans_eq
    (by rw [gap_symm q A])

theorem small_add (a : Point) (hY : ∀ i, Y i ≤ c/2) (f : Point → ℝ) (hf : ∀ X, 0 ≤ f X) :
    ∑ X ∈ cube a ((c+1)/2), f (X+Y) ≤ ∑ X ∈ cube a c, f X := by
  rw [← sum_image (f := f) (g := fun X => X+Y) (fun _ _ _ _ h => add_right_cancel h)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x)
  intro X hx
  obtain ⟨Z,hz,rfl⟩ := mem_image.mp hx
  refine cube_mem.mpr fun i => ?_
  have ht := cube_mem.mp hz i
  rw [Pi.add_apply]
  have := hY i
  omega

theorem adjacent_dist (hc : 0 < c) (hY : ∀ i, Y i ≤ c/2)
    (s : ℕ) (A : Weighted (Site L)) (a : Point) :
    dist P s 0 Y ≤ 32 * ((∑ X ∈ cube a c, fromBox P s A X) / (c:ℝ)^3) := by
  let f := fromBox P s A
  have hh (X : Point) : dist P s 0 Y ≤ 2*(f X + f (X+Y)) := by
    rw [← dist_add P _ _ _ X,zero_add,add_comm Y]
    exact fromBox_cost P _ _ _ _
  have he := sum_le_sum (s := cube a ((c+1)/2)) fun X _ => hh X
  rw [sum_const,nsmul_eq_mul,cube_size,← mul_sum,sum_add_distrib] at he
  have hu := small_add a hY f (fromBox_nonneg P s A)
  have hv := small_add a (c := c) (Y := 0) (by simp) f (fromBox_nonneg P s A)
  simp only [add_zero] at hv
  have hq : ((c:ℝ)^3) ≤ 8 * (↑(((c+1)/2)^3:ℕ):ℝ) := by
    have hx : c^3 ≤ 8 * ((c+1)/2)^3 := by
      rw [show 8 = (2:ℕ)^3 by decide,← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hx
  have hd : 0 ≤ dist P s 0 Y := fromBox_nonneg P _ _ _
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold f at he hu hv
  linarith only [he,hu,hv,mul_le_mul_of_nonneg_right hq hd]

end Mott.Profile
