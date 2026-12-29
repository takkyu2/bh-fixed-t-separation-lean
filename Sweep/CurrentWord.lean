module

public import Sweep.CurrentMark
public import Sweep.CurrentSingle

/-! # Transporting additive edge scores through the finite event series -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


def line (q : Event L → ℝ) (w : Word L n) := ∑ i, q (w i)

def pairScore (q : Event L → ℝ) (w : Word L n) :=
  (line q w ^ 2 - line (fun e => q e ^ 2) w) / 2

def weighted (v g : ℝ) (F : Word L n → ℝ) : M L :=
  .of fun x y => ∑ w, if finalSite x w = y then weight v g x w * F w else 0

theorem split (v g : ℝ) (q : Event L → ℝ) (F : Word L (n+1) → ℝ) (f h : Word L n → ℝ)
    (he : ∀ e w, F (Fin.cons e w) = f w + q e * h w) :
    weighted v g F = walk L v g * weighted v g f + insertWeight v g q * weighted v g h := by
  ext x y
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,walk_action v g x
    (fun z => weighted v g f z y),marked_action v g q x (fun z => weighted v g h z y),
    ← sum_add_distrib]
  simp only [weighted,of_apply]
  rw [Mott.sum_words]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have hall : finalSite x (Fin.cons e w) = finalSite (advance x e) w := by
    simp only [finalSite,List.ofFn_cons,List.foldl_cons]
  simp only [hall,weight,List.ofFn_cons,List.foldr_cons,he]
  split <;> ring

theorem weighted_one (v g : ℝ) (L n : ℕ) :
    weighted v g (fun _ : Word L n => 1) = walk L v g ^ n := by
  induction n with
  | zero => ext; simp [weighted,weight,finalSite,Matrix.one_apply]
  | succ n ih =>
    rw [split v g (fun _ => 0) _ (fun _ : Word L n => 1) (fun _ => 0) (by simp),
      ih,pow_succ' (walk L v g),show weighted v g (fun _ : Word L n => 0) = 0 by ext; simp [weighted],
      mul_zero,add_zero]

theorem line_step (q : Event L → ℝ) (e : Event L) (w : Word L n) :
    line q (Fin.cons e w) = q e + line q w := by
  simp [line,Fin.sum_univ_succ]

def scored (v g : ℝ) (q : Event L → ℝ) := triple (walk L v g) (insertWeight v g q)

theorem one_record (v g : ℝ) (q : Event L → ℝ) (n : ℕ) :
    weighted v g (line (n := n) q) = corner 1 (scored v g q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero,corner_empty 1 (by decide)]
    ext; simp [weighted,line]
  | succ n ih =>
    rw [split v g q _ (line (n := n) q) (fun _ => 1)
      (fun e w => by rw [line_step,mul_one,add_comm]),ih,weighted_one,scored,pow_succ' (triple _ _),
      first_step,corner_end]

theorem two_record (v g : ℝ) (q : Event L → ℝ) (n : ℕ) :
    weighted v g (pairScore (n := n) q) = corner 0 (scored v g q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero,corner_empty 0 (by decide)]
    ext; simp [weighted,pairScore,line]
  | succ n ih =>
    rw [split v g q _ (pairScore (n := n) q) (line q)
      (fun e w => by unfold pairScore; rw [line_step,line_step]; ring),ih,one_record,
      scored,pow_succ' (triple _ _),second_step]

end Sweep.Current
