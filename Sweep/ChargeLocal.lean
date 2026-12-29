module

public import Sweep.Attribution

/-! # Exponential locality of the cell charge without a bound on its size -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  {F : Catalogue V Ω} {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

variable {r : V → ℝ} {R : ℝ}

namespace Close
variable (h : F.Close w (F.confine D w) Q (F.freeLevel w) (F.freeLevel (F.confine D w)) r
    (Real.exp (-R)))
include h

theorem vacancy (hD : ∀ x, r x ≤ R → x ∈ D) (hx : r x = 0)
    (hp : p ∈ F.hits univ x) :
    |w p * F.vacuum w p - F.confine D w p * F.vacuum (F.confine D w) p| ≤
      Real.exp (-R) * (w p * (tax (F.ban p) * Real.exp (F.size p))) := by
  obtain ⟨hp,hx'⟩ := F.mem_hits.mp hp
  have hb : anchored r (F.size p) (F.ban p) := by
    intro y hy
    simpa [hx] using h.profile p hp x hx' y hy
  have hw := h.left p
  by_cases hc : F.supp p ⊆ D
  · have ht := h.excluded (F.ban p) 0 (F.size_nonneg _) hb
    rw [gap,F.free_vacuum,F.free_vacuum,extent,show qcost 0 = 1 by simp [qcost],mul_one] at ht
    rw [show F.confine D w p = w p from ite_eq_left hc,← mul_sub,abs_mul,abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left ht hw).trans_eq (by ring)
  have hs : R < F.size p := lt_of_not_ge fun he =>
    hc fun y hy => hD y ((hb y (F.graph.subset_near _ hy)).trans he)
  have hu := F.vacuum_mem h.left p
  rw [show F.confine D w p = 0 from ite_eq_right hc,zero_mul,sub_zero,
    abs_of_nonneg (mul_nonneg hw hu.1),mul_left_comm]
  refine mul_le_mul_of_nonneg_left (hu.2.trans ?_) hw
  rw [mul_left_comm,← Real.exp_add]
  exact one_le_mul_of_one_le_of_one_le (tax_one _) (Real.one_le_exp_iff.mpr (by linarith))

theorem charge_piece (hD : ∀ x, r x ≤ R → x ∈ D) (hx : r x = 0)
    (hp : p ∈ F.hits univ x) :
    |w p * F.vacuum w p * ((Q p:ℝ)/F.size p) -
      F.confine D w p * F.vacuum (F.confine D w) p * ((Q p:ℝ)/F.size p)| ≤
      Real.exp (-R) * (shield w (F.confine D w) Q p * F.expenses Q p) := by
  have hw := h.left p
  have hs : 1 ≤ F.size p := by
    have ht := card_pos.mpr (show (F.supp p).Nonempty from ⟨x,(F.mem_hits.mp hp).2⟩)
    unfold size
    exact_mod_cast ht
  have hm : |(Q p:ℝ)/F.size p| ≤ qcost (Q p) := by
    rw [abs_div,abs_of_nonneg (F.size_nonneg _)]
    exact (div_le_self (abs_nonneg _) hs).trans (le_add_of_nonneg_left zero_le_one)
  have ht := tax_pos (F.ban p)
  rw [← sub_mul,abs_mul]
  refine (mul_le_mul (h.vacancy hD hx hp) hm (abs_nonneg _) (by positivity)).trans ?_
  have hz : w p ≤ shield w (F.confine D w) Q p := (le_max_left _ _).trans
    (le_mul_of_one_le_right (hw.trans (le_max_left _ _)) (qcost_one _))
  unfold expenses
  have hq := qcost_pos (Q p)
  convert mul_le_mul_of_nonneg_left hz (show 0 ≤ Real.exp (-R) *
    (tax (F.ban p) * Real.exp (F.size p) * qcost (Q p)) by positivity) using 1 <;> ring

end Close
end Mott.Catalogue

