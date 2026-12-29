module

public import Sweep.RationRate

/-! # A unit translation moves only one face of the spatial averaging cube -/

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


theorem face_mean (i : Axis) (a : Fin b) :
    (unif (Site b)).eval (fun x => flag (x i = a)) * b = 1 := by
  let P := unif (Site b)
  have h (j : Fin b) : P.eval (fun x => flag (x i = j)) = P.eval (fun x => flag (x i = a)) := by
    unfold P
    rw [← unif_equiv (Equiv.addRight (fun _ : Axis => j-a))
      (fun x : Site b => flag (x i = j))]
    refine P.eval_congr fun x _ => ?_
    change flag (x i + (j-a) = j) = _
    rw [show x i + (j-a) = j ↔ x i = a by rw [← eq_sub_iff_add_eq,sub_sub_cancel]]
  have hs (x : Site b) : ∑ j : Fin b, flag (x i = j) = 1 := by
    rw [sum_eq_single_of_mem (x i) (mem_univ _),flag_one rfl]
    exact fun _ _ hj => flag_zero hj.symm
  have he := P.eval_sum (univ : Finset (Fin b)) (fun j x => flag (x i = j))
  have ht : P.total = 1 := unif_total _
  simp only [hs,h,P.const_eval ht,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at he
  exact (mul_comm _ _).trans he.symm

def rim (b : ℕ) [NeZero b] : Fin b := ⟨b-1,by have := NeZero.pos b; omega⟩
theorem advance_offset (i : Axis) (x : Site b) (h : x i ≠ rim b)
    (L : ℕ) [NeZero L] :
    offset L (ahead x i) = ahead (offset L x) i := by
  have he : (x i).val + 1 < b := by
    have := (x i).isLt
    have h₀ : (x i).val ≠ b-1 := fun he => h (Fin.ext he)
    omega
  funext j
  by_cases hj : j = i
  · subst j
    rw [ahead,ahead,offset_cast,Function.update_self,Function.update_self,offset_cast,
      finRotate_apply,finRotate_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod,
      Nat.mod_eq_of_lt he,Nat.cast_add,Nat.cast_one]
  simp only [ahead,offset_cast,Function.update_of_ne hj]

end Mott.Spatial
