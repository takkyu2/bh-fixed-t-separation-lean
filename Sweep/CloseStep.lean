module

public import Sweep.CloseData

/-! # The occupied branch of one deletion step -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  {F : Catalogue V Ω} {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

variable {t t' : ℤ → ℝ} {k : ℤ} {r : V → ℝ} {j ε M : ℝ} {f : Finset Ω → ℝ}

namespace Close
variable (h : F.Close w w' Q t t' r ε)
include h

theorem one_piece (hx : r x ≤ j) (hp : p ∈ F.hits (univ \ S) x)
    (hf : F.Local T f)
    (hM : 0 ≤ M)
    (he : F.gap w w' Q t t' (S ∪ F.ban p) (k - Q p) f ≤
      M * extent (S ∪ F.ban p) (k-Q p) (j + F.size p)) :
    |w p * F.read w Q t (S ∪ F.ban p) (k-Q p) f -
      w' p * F.read w' Q t' (S ∪ F.ban p) (k-Q p) f| ≤
      (M+ε) * extent S k j * (shield w w' Q p * F.expenses Q p) := by
  obtain ⟨hp,hx'⟩ := F.mem_hits.mp hp
  have he' := he.trans (mul_le_mul_of_nonneg_left (F.extent_union S Q k j p) hM)
  have hm := h.mismatch p (F.objects_mono sdiff_subset hp) x hx'
  have hw := h.left p
  have hε := h.error
  have hs : w p ≤ shield w w' Q p := (le_max_left _ _).trans
    (le_mul_of_one_le_right (hw.trans (le_max_left _ _)) (qcost_one _))
  have hb := F.read_bounds (Q := Q) (k := k-Q p) (S := S ∪ F.ban p) h.right h.other hf
  rw [h.unit] at hb
  have h₁ : Real.exp (r x + F.size p) ≤ extent S k j * F.expenses Q p := by
    rw [Real.exp_add]
    exact mul_le_mul ((Real.exp_le_exp.mpr hx).trans (exp_le_extent S k j))
      (F.exp_le_expenses Q p) (Real.exp_pos _).le ((Real.exp_pos _).le.trans (exp_le_extent _ _ _))
  have hm' := hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hε) (hw.trans hs))
  refine (abs_sub_le _ (w p * F.read w' Q t' (S ∪ F.ban p) (k-Q p) f) _).trans ?_
  rw [← mul_sub,← sub_mul,abs_mul,abs_of_nonneg hw,abs_mul,abs_of_nonneg hb.1]
  exact (add_le_add (mul_le_mul hs he' (abs_nonneg _) (hw.trans hs))
    ((mul_le_of_le_one_right (abs_nonneg _) hb.2).trans hm')).trans_eq (by ring)

def anchored (r : V → ℝ) (j : ℝ) (S : Finset V) := ∀ x ∈ S, r x ≤ j

theorem next_region (hr : anchored r j S) (hx : r x ≤ j) (hp : p ∈ F.hits (univ \ S) x) :
    anchored r (j + F.size p) (S ∪ F.ban p) := by
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · exact (hr y hy).trans (le_add_of_nonneg_right (F.size_nonneg _))
  obtain ⟨hp,hx'⟩ := F.mem_hits.mp hp
  exact (h.profile p (F.objects_mono sdiff_subset hp) x hx' y hy).trans (by gcongr)

end Close
end Mott.Catalogue

