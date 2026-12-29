module

public import Sweep.SpaceShift
public import Sweep.TagLocal

/-! # Uniform cubic bounds for every discrete radius -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {L R T : ℕ} [NeZero L] {a b c : Site L} {f : Site L → ℝ}

def near (a : Site L) (R : ℕ) := univ.filter fun y => separation a y ≤ R

omit [NeZero L] in
@[simp] theorem in_near : b ∈ near a R ↔ separation a b ≤ R := by simp [near]

omit [NeZero L] in
theorem at_center (a : Site L) (R : ℕ) : a ∈ near a R :=
  in_near.mpr (le_of_eq_of_le (Mott.sep_self a) (Nat.zero_le _))

theorem near_sum (a : Site L) (R : ℕ) (v : Site L → ℝ) :
    ∑ y ∈ near a R, v y = ∑ y ∈ near 0 R, v (a+y) := by
  simp only [near,sum_filter]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft a)]
  refine sum_congr rfl fun y _ => ?_
  have h := translate_sep 0 y a
  rw [add_zero] at h
  simp only [Equiv.coe_addLeft,h]

theorem near_upper (a : Site L) (hr : 0 < R) : #(near a R) ≤ (5*R)^3 := by
  have hw : Mott.Patch.width R ≤ 5*R := by unfold Mott.Patch.width; omega
  rcases le_total (Mott.Patch.width R) L with h|h
  · refine le_trans ?_ (Nat.pow_le_pow_left hw 3)
    change #(Mott.Tags.ball a R) ≤ _
    simpa only [Mott.Patch.sheet,card_product,card_univ,Fintype.card_fin,zero_add,one_mul]
      using Mott.Tags.ball_count h a 0
  refine (card_le_univ _).trans ?_
  rw [show Fintype.card (Site L) = L^3 from Mott.site_card _]
  exact Nat.pow_le_pow_left (h.trans hw) 3

theorem near_lower (a : Site L) (hl : R ≤ L) : R^3 ≤ #(near a (3*R)) := by
  let g := fun x : Site R => fun i : Axis => Fin.castLE hl (x i)
  have hinj : Function.Injective (fun x => a + g x) := by
    intro x y h
    exact funext fun i => Fin.ext (congrArg (@Fin.val L) (congrFun (add_left_cancel h) i))
  rw [← show Fintype.card (Site R) = R^3 from Mott.site_card _,← card_univ]
  apply card_le_card_of_injOn (fun x => a + g x) _ hinj.injOn
  intro x _
  have hh := translate_sep 0 (g x) a
  rw [add_zero] at hh
  change a + g x ∈ near a (3*R)
  rw [in_near,hh]
  have h (i : Axis) : Mott.ringSep 0 (g x i) ≤ R := by
    simp only [Mott.ringSep,Nat.dist,Fin.val_zero,g,Fin.val_castLE]
    omega
  exact (sum_le_sum (fun i _ => h i)).trans (by simp [Axis])

end Sweep.Chain
