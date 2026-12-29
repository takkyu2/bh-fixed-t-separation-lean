module

public import Sweep.PeriodSystem

/-! # Counting an end face of a cube and cancellation at its interior sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] [NeZero a] {x y k : Site L} {R : ℝ}


theorem one_face (i : Axis) (b : Fin a) :
    (a:ℝ) * ∑ u : Site a, flag (u i = b) = ((a^3:ℕ):ℝ) := by
  let f (u : Site a) := flag (u i = b)
  have h (v : Fin a) : ∑ u : Site a, flag (v + u i = b) = ∑ u, f u :=
    Equiv.sum_comp (Equiv.addLeft (fun _ => v : Site a)) f
  have he (u : Site a) : ∑ v, flag (v + u i = b) = 1 := by
    refine (Equiv.sum_comp (Equiv.addRight (u i)) (fun z => flag (z = b))).trans ?_
    rw [sum_eq_single b]
    · exact flag_one rfl
    · exact fun _ _ h => flag_zero h
    simp
  have ht := sum_congr (s₁ := univ) rfl fun v _ => h v
  rw [sum_comm] at ht
  simpa only [f,he,sum_const,card_univ,site_card,Fintype.card_fin,nsmul_eq_mul,mul_one]
    using ht.symm

open scoped Fin.NatCast

theorem next_val (z : Fin a) (hz : z.val+1 < a) :
    (finRotate a z).val = z.val+1 := by
  rw [finRotate_apply,← Nat.cast_one (R := Fin a),Fin.val_add,
    Fin.natCast_eq_mk (show 1 < a by omega)]
  exact Nat.mod_eq_of_lt hz

theorem next_offset (ha : a ≤ L) (i : Axis) (u : Site a) (h : (u i).val+1 < a) :
    offset L (Sweep.ahead u i) = Sweep.ahead (offset L u) i := by
  funext j
  apply Fin.ext
  rw [offset_val ha]
  by_cases he : j = i
  · subst j
    have hh : (offset L u i).val+1 < L := by rw [offset_val ha]; exact h.trans_le ha
    simp only [Sweep.ahead,Function.update_self,next_val _ h,next_val _ hh,offset_val ha]
  simp only [Sweep.ahead,Function.update_of_ne he,offset_val ha]

end Mott.Spatial
