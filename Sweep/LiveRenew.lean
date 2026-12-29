module

public import Sweep.LiveField

/-! # Resolvent, source charges and energy on the same retained circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

open Spray

variable (S : Spray α)

def renewalMatrix (B : Finset α) : Matrix B B ℝ :=
  Matrix.of fun y x => leaving D S B (source y) x

omit [Fintype α] in
theorem datum_sum (B : Finset α) (q : α → ℝ) : (∑ z, datum B q z) = flow q B :=
  sum_attach B q

theorem renewal_matrix (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) :
    Renew (1-r) (live D B c) (renewalMatrix D S B) := by
  suffices Renew (1-r) (live D B c)ᵀ (renewalMatrix D S B)ᵀ by
    simpa only [transpose_transpose] using this.flip
  unfold Renew
  rw [sub_mul,one_mul,smul_mul_assoc]
  ext x y
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  have hh := leaving_tilt D S hs hb hc hr (source y) x
  rw [sub_eq_iff_eq_add]
  have he : (if x = y then 1 else 0 : ℝ) = source y.val x.val := by
    by_cases h : x = y <;> simp [source,h]
  rw [he]
  exact hh

theorem live_trace (hs : Covers D S) (hc : mesh (D.run c) P = B) (q : α → ℝ) :
    (∑ z : B, datum B q z * (renewalMatrix D S B z z - 1)) = kernelTrace D S B q := by
  rw [kernelTrace,← sum_attach B]
  refine sum_congr (show (univ : Finset B) = B.attach from rfl) fun z _ => ?_
  rw [renewalMatrix,Matrix.of_apply,leaving_eq D S (portion_pos D S hs hc) _ z.property,
    source,ite_eq_left rfl,datum]
  ring

theorem live_energy (hs : Covers D S) (hc : mesh (D.run c) P = B) (q : α → ℝ) :
    kernelEnergy D S B q =
      2 * (∑ z, datum B q z * datum B (leaving D S B q) z) - square (datum B q) := by
  rw [kernelEnergy,← sum_attach,square,mul_sum,← sum_sub_distrib]
  refine sum_congr (show B.attach = (univ : Finset B) from rfl) fun z _ => ?_
  rw [datum,datum,leaving_eq D S (portion_pos D S hs hc) q z.property]
  ring

end Mott.Wind.Resolvent
