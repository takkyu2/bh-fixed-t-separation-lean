module

public import Sweep.CloseSplit

/-! # Contraction for arbitrary excluded sets, uniformly in their location and charge -/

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

theorem normalize (S : Finset V) (k : ℤ) {j : ℝ} (hj : 0 ≤ j) :
    F.gap w w' Q t t' S k (fun _ => 1) ≤ (ε+1) * extent S k j := by
  have he := h.initial k
  have hu := h.unit k
  have hl := F.read_bounds (Q := Q) (k := k) (S := S) h.left h.target (F.local_one ∅)
  have hr := F.read_bounds (Q := Q) (k := k) (S := S) h.right h.other (F.local_one ∅)
  rw [hu] at hr
  have hε := h.error
  have ht := cost_le_extent S k hj
  have ho := (qcost_one k).trans ht
  have hm := he.trans (mul_le_mul_of_nonneg_left ht hε)
  exact abs_le.mpr ⟨by linarith only [hr.2,hl.1,ho,mul_nonneg hε (zero_le_one.trans ho)],
    by linarith only [hl.2,hr.1,ho,(abs_le.mp hm).2]⟩

theorem iterate (n : ℕ) (S : Finset V) (k : ℤ) {j : ℝ} (hj : 0 ≤ j)
    (hr : anchored r j S) :
    F.gap w w' Q t t' S k (fun _ => 1) ≤ (ε+(19/20:ℝ)^n) * extent S k j := by
  have hε := h.error
  induction n generalizing S k j with
  | zero => simpa using h.normalize S k hj
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · subst S
      rw [gap,h.unit]
      exact (h.initial k).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
        (cost_le_extent _ _ hj) (qcost_pos _).le (by positivity))
    obtain ⟨x,hx⟩ := hS
    have hx' := hr x hx
    have hr' : anchored r j (S.erase x) := fun y hy => hr y (mem_of_mem_erase hy)
    have he := h.backwards (S := S.erase x) (k := k) hx'
      (show 0 ≤ ε+(19/20:ℝ)^n by positivity)
      (fun p hp => ih _ _ (add_nonneg hj (F.size_nonneg p)) (h.next_region hr' hx' hp))
    have hh := he.trans (add_le_add (ih _ k hj hr') le_rfl)
    rw [← insert_erase hx,pow_succ,extent_insert (notMem_erase _ _)]
    refine hh.trans ?_
    have hd := (qcost_pos k).trans_le (cost_le_extent (S.erase x) _ hj)
    linarith only [mul_nonneg hε hd.le,mul_nonneg (show 0 ≤ (19/20:ℝ)^n by positivity) hd.le]

theorem excluded (S : Finset V) (k : ℤ) {j : ℝ} (hj : 0 ≤ j)
    (hr : anchored r j S) :
    F.gap w w' Q t t' S k (fun _ => 1) ≤ ε * extent S k j := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 19/20) (by norm_num)
  have hu := (ht.const_add ε).mul_const (extent S k j)
  rw [add_zero] at hu
  exact ge_of_tendsto hu (Eventually.of_forall fun n => h.iterate n S k hj hr)

end Close
end Mott.Catalogue

