module

public import Sweep.FilmCross

/-! # Recovering the fair exchange coins and the aligned routing from a sample -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512


variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent

open Spatial
variable [NeZero p] [Fintype τ] [DecidableEq τ]




omit [Fintype τ] [DecidableEq τ] in
theorem cancel_replace (c : Toss B.Mark) (π : Reel p n m) :
    B.contacts.replace c (B.contacts.replace c π) = π := by
  have he : xorBits c c = fun _ => false := by
    funext i
    unfold xorBits
    cases c i <;> rfl
  rw [← Contacts.replace_xor,he,B.replace_off]

omit [Fintype τ] [DecidableEq τ] in
theorem undo_straight (π : Reel p n m) :
    B.contacts.replace (B.orient π) (B.straight π) = π := B.cancel_replace _ _

omit [Fintype τ] [DecidableEq τ] in
theorem aligned_orient (ha : B.Aligned π) (c : Toss B.Mark) :
    B.orient (B.contacts.replace c π) = c := by
  funext i
  have hl := (ha.straight i _ (Or.inl rfl)).trans (B.left_site i)
  have hr := (ha.straight i _ (Or.inr rfl)).trans (B.right_site i)
  have he := B.exit_flip ha.follows c (show B.Input i (B.left i) from Or.inl rfl)
  have hx : B.contacts.flip c (B.left i) = if c i then B.right i else B.left i :=
    B.contacts.flip_left c i
  rw [orient,he,hx]
  cases hc : c i <;> simp [hl,hr,(B.valid i).diff.symm]

omit [Fintype τ] [DecidableEq τ] in
theorem aligned_straight (ha : B.Aligned π) (c : Toss B.Mark) :
    B.straight (B.contacts.replace c π) = π := by
  rw [straight,B.aligned_orient ha,B.cancel_replace]

theorem align_pair (f : Reel p n m → Toss B.Mark → ℝ) :
    (spool B.slots B.z).eval (fun π => f (B.straight π) (B.orient π)) =
    (spool B.slots B.z).eval (fun π => (fair B.Mark).law.eval (f (B.straight π))) := by
  rw [← B.align_law,← Weighted.positive_eval,
    ← Weighted.positive_eval (spool B.slots B.z) (fun π => (fair B.Mark).law.eval (f _))]
  refine Weighted.eval_congr _ fun π hπ => Weighted.eval_congr _ fun c _ => ?_
  have ha := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  rw [B.aligned_straight ha,B.aligned_orient ha]

end Mott.Book
