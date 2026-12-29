module

public import Sweep.RidgeEarly

/-! # Combining trace charges in the spatial norm -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

open Bose

omit [NeZero L] [DecidableEq X] in
theorem score_spectrum (s : X → Site L) (v : X → ℝ) (k : Site L) :
    Current.spectrum (collect s (fun x => v x)) k = ∑ x, (v x:ℂ) * wave (s x) k := by
  rw [Current.spectrum]
  simp_rw [mul_comm (wave _ k) _]
  exact collect_pair s (fun x => v x) (fun z => wave z k)

omit [DecidableEq X] in
theorem norm_join (s : X → Site L) (u v : X → ℝ) :
    normCost s (u+v) ≤ 2 * normCost s u + 2 * normCost s v := by
  simp only [normCost,Current.neg,score_spectrum]
  simp only [Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib,
    ← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  conv_rhs => rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  exact (mul_le_mul_of_nonneg_left (norm_add_two (∑ x, (u x:ℂ) * wave (s x) k)
    (∑ x, (v x:ℂ) * wave (s x) k)) (green_pos k).le).trans_eq (by ring)

omit [NeZero L] [DecidableEq X] in
theorem norm_flip (s : X → Site L) (u : X → ℝ) :
    normCost s (-u) = normCost s u := by
  simp only [normCost,Current.neg,score_spectrum]
  simp only [Pi.neg_apply,Complex.ofReal_neg,neg_mul,sum_neg_distrib,
    norm_neg]

omit [DecidableEq X] in
theorem norm_sub (s : X → Site L) (u v : X → ℝ) :
    normCost s (u-v) ≤ 2 * normCost s u + 2 * normCost s v := by
  rw [sub_eq_add_neg,← norm_flip s v]
  exact norm_join _ _ _

theorem packet_split (K : Matrix X X ℝ) (q : X → ℝ) (S : Finset ℕ) (a : ℕ → ℝ)
    (n : ℕ) :
    packet K q S a = packet K q (S.filter fun j => j+1 < n) a +
      packet K q (S.filter fun j => ¬j+1 < n) a := by
  funext x
  exact (sum_filter_add_sum_filter_not S _ _).symm

end Sweep.Chain
