module

public import Sweep.GeoSeries
public import Mott.Cubic

/-! # The local chart holds on every integer torus of side at least nineteen -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


open Mott
open scoped Fin.CommRing
variable {L : ℕ} [NeZero L]

def reduce (L : ℕ) [NeZero L] : Lift →+ Site L where
  toFun x := ![(Int.cast x.1 : Fin L), (Int.cast x.2.1 : Fin L), (Int.cast x.2.2 : Fin L)]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp

def hood (L : ℕ) [NeZero L] (x : Site L) :=
  univ.image fun d => x + reduce L (vec d)

theorem small_cast (hl : 19 ≤ L) (a b : ℤ) (ha : |a| ≤ 9) (hb : |b| ≤ 9)
    (he : (Int.cast a : Fin L) = Int.cast b) : a = b := by
  have he' := congrArg Fin.val he
  rw [Fin.val_intCast,Fin.val_intCast] at he'
  have hm : a ≡ b [ZMOD L] := by
    have ha' := Int.emod_nonneg a (by omega : (L:ℤ) ≠ 0)
    have hb' := Int.emod_nonneg b (by omega : (L:ℤ) ≠ 0)
    unfold Int.ModEq
    omega
  rw [abs_le] at ha hb
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp hm) (by omega)
  omega

def torus (hl : 19 ≤ L) : Frame (hood L) where
  emb := reduce L
  faithful := by
    intro x y hx hy he
    exact Prod.ext (small_cast hl _ _ hx.1 hy.1 (congrFun he 0))
      (Prod.ext (small_cast hl _ _ hx.2.1 hy.2.1 (congrFun he 1))
        (small_cast hl _ _ hx.2.2 hy.2.2 (congrFun he 2)))
  image x y := by simp [hood,eq_comm]

def stepPos : Axis → Dir := ![0,2,4]

theorem east (x : Site L) (i : Axis) : ahead x i = x + reduce L (vec (stepPos i)) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [ahead,stepPos,vec,reduce,finRotate_apply,Function.update]

theorem hood_symm (x y : Site L) (h : y ∈ hood L x) : x ∈ hood L y := by
  obtain ⟨d,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨invDir d,mem_univ _,by rw [vec_neg,map_neg,add_neg_cancel_right]⟩

theorem east_mem (x : Site L) (i : Axis) : ahead x i ∈ hood L x :=
  mem_image.mpr ⟨stepPos i,mem_univ _,(east x i).symm⟩

theorem Frame.degree {S : Type} [AddCommGroup S] [DecidableEq S] {A : S → Finset S}
    (F : Frame A) (x : S) : (A x).card = 6 := by
  rw [← F.range,card_image_of_injective _ (F.injective x)]
  simp [Dir]

theorem Frame.simple {S : Type} [AddCommGroup S] {A : S → Finset S}
    (F : Frame A) (x : S) : x ∉ A x := by
  rw [F.image]
  rintro ⟨d,hd⟩
  exact vec_ne d (F.faithful ((small_vec d).mono (by decide)) (small_zero.mono (by decide))
    (by rw [map_zero]; exact add_left_cancel (hd.symm.trans (add_zero x).symm)))

theorem cubic_series (hl : 19 ≤ L) (x : Site L) (n : ℕ) :
    series (hood L) n x [] ≤ 1610826746 * (9999/10000:ℝ)^n :=
  geometric (torus hl) x n

end Sweep.Geo
