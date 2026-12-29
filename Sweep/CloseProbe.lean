module

public import Sweep.CloseIteration

/-! # Uniform comparison for all bounded observations of the pieces hitting a fixed finite set -/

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

omit h in
theorem gap_empty (hf : F.Local ∅ f) (k : ℤ) (S : Finset V) :
    F.gap w w' Q t t' S k f ≤ F.gap w w' Q t t' S k (fun _ => 1) := by
  have hc : f = fun _ => f ∅ := funext fun A => hf.2 A ∅ (by simp)
  have he (w : Ω → ℝ) (t : ℤ → ℝ) :
      F.read w Q t S k f = F.read w Q t S k (fun _ => 1) * f ∅ := by
    conv_lhs => rw [hc]
    simp only [read,massOn,sum_mul,mul_assoc,mul_one]
  rw [gap,he,he,← sub_mul,abs_mul,abs_of_nonneg (hf.1 _).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf.1 _).2

omit h in
theorem gap_ignore (hx : x ∈ S) (f : Finset Ω → ℝ) :
    F.gap w w' Q t t' S k f = F.gap w w' Q t t' S k (fun A => f (F.ignoreAt x A)) := by
  rw [gap,gap,F.read_ignore hx,F.read_ignore (w := w') (t := t') hx]

theorem observed (S : Finset V) (k : ℤ) (hj : 0 ≤ j)
    (hr : anchored r j S) (ht : anchored r j T) (hf : F.Local T f) :
    F.gap w w' Q t t' S k f ≤ ε*2^T.card * extent S k j := by
  induction T using Finset.induction_on generalizing S k j f with
  | empty =>
    rw [card_empty,pow_zero,mul_one]
    exact (gap_empty hf k S).trans (h.excluded S k hj hr)
  | @insert x T hx ih =>
    have he := h.error
    have hh := ht x (mem_insert_self _ _)
    have ht' : anchored r j T := fun y hy => ht y (mem_insert_of_mem hy)
    have hm := (qcost_pos k).trans_le (cost_le_extent S _ hj)
    have hv : ε ≤ ε*2^T.card := le_mul_of_one_le_right he (one_le_pow₀ (by norm_num))
    rw [card_insert_of_notMem hx,pow_succ]
    by_cases hs : x ∈ S
    · rw [gap_ignore hs f]
      exact (ih S k hj hr ht' (F.local_ignore hf)).trans (by
        linarith only [mul_nonneg (le_trans he hv) hm.le])
    have ha : anchored r j (insert x S) := fun y hy => by
      rcases mem_insert.mp hy with rfl|hy
      · exact hh
      exact hr _ hy
    have hu := h.forwards (S := S) (k := k) hh hf
      (show 0 ≤ ε*2^T.card by positivity) (fun p hp => by
        have he' : x ∈ S ∪ F.ban p := mem_union_right _
          (F.graph.subset_near _ (F.mem_hits.mp hp).2)
        rw [gap_ignore he']
        have hd := F.size_nonneg p
        exact ih _ _ (add_nonneg hj hd) (h.next_region hr hh hp)
          (fun y hy => (ht' y hy).trans (le_add_of_nonneg_right hd))
          (F.local_ignore (F.local_insert hf p)))
    have hb := ih _ k hj ha ht' (F.local_ignore hf)
    rw [← gap_ignore (mem_insert_self x S) f,extent_insert hs] at hb
    exact hu.trans ((add_le_add hb le_rfl).trans (by
      linarith only [mul_le_mul_of_nonneg_right hv hm.le,mul_nonneg he hm.le]))

theorem local_bound (k : ℤ) (hj : 0 ≤ j) (ht : anchored r j T) (hf : F.Local T f) :
    F.gap w w' Q t t' ∅ k f ≤ ε*2^T.card * (qcost k * Real.exp j) := by
  simpa only [extent,tax,card_empty,pow_zero,one_mul] using
    h.observed ∅ k hj (by simp [anchored]) ht hf

end Close
end Mott.Catalogue

