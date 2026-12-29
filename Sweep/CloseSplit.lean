module

public import Sweep.CloseStep

/-! # Both directions of the single-cell recurrence -/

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

def charged (F : Catalogue V Ω) (w : Ω → ℝ) (Q : Ω → ℤ) (t : ℤ → ℝ)
    (S : Finset V) (k : ℤ) (f : Finset Ω → ℝ) (x : V) :=
  ∑ p ∈ F.hits (univ \ S) x, w p * F.read w Q t (S ∪ F.ban p)
    (k - Q p) (fun A => f (insert p A))

theorem charged_bound (hx : r x ≤ j) (hf : F.Local T f) (hM : 0 ≤ M)
    (he : ∀ p ∈ F.hits (univ \ S) x,
      F.gap w w' Q t t' (S ∪ F.ban p) (k - Q p) (fun A => f (insert p A)) ≤
        M * extent (S ∪ F.ban p) (k-Q p) (j + F.size p)) :
    |charged F w Q t S k f x - charged F w' Q t' S k f x| ≤
      (M+ε) * extent S k j / 1024 := by
  have hε := h.error
  have hj := (Real.exp_pos _).trans_le (exp_le_extent S k j)
  rw [charged,charged,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp =>
    h.one_piece hx hp (F.local_insert hf p) hM (he p hp)).trans ?_)
  rw [← mul_sum,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h.narrow _ _) (by positivity)

theorem backwards (hx : r x ≤ j) (hM : 0 ≤ M)
    (he : ∀ p ∈ F.hits (univ \ S) x,
      F.gap w w' Q t t' (S ∪ F.ban p) (k - Q p) (fun _ => 1) ≤
        M * extent (S ∪ F.ban p) (k-Q p) (j + F.size p)) :
    F.gap w w' Q t t' (insert x S) k (fun _ => 1) ≤
      F.gap w w' Q t t' S k (fun _ => 1) + (M+ε) * extent S k j / 1024 := by
  have hb := h.charged_bound hx (F.local_one ∅) hM he
  have hh (a b : ℝ) : |a| ≤ |a+b|+|b| := by simpa using abs_sub (a+b) b
  unfold gap
  rw [F.read_delete w Q t S k _ x,F.read_delete w' Q t' S k _ x,add_sub_add_comm]
  exact (hh _ _).trans (add_le_add le_rfl hb)

theorem forwards (hx : r x ≤ j) (hf : F.Local T f) (hM : 0 ≤ M)
    (he : ∀ p ∈ F.hits (univ \ S) x,
      F.gap w w' Q t t' (S ∪ F.ban p) (k - Q p) (fun A => f (insert p A)) ≤
        M * extent (S ∪ F.ban p) (k-Q p) (j + F.size p)) :
    F.gap w w' Q t t' S k f ≤ F.gap w w' Q t t' (insert x S) k f +
      (M+ε) * extent S k j / 1024 := by
  have hb := h.charged_bound hx hf hM he
  unfold gap
  rw [F.read_delete w Q t S k _ x,F.read_delete w' Q t' S k _ x,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

end Close
end Mott.Catalogue

