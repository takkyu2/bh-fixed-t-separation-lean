module

public import Sweep.CoilMean

/-! # The price of a finite geometric failure, with no regularity hypotheses on the graph -/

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

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

variable [NeZero L] {N m : ℕ} {R : ℝ}

open Spray

variable (S : Spray α)

def sizing (L Q J N m t : ℕ) (R : ℝ) :=
  L ≤ 2^J ∧ window Q L ≤ 2^N ∧ spanFactor N ≤ L ∧ 8*m+3 ≤ L ∧ 1 ≤ Q ∧
  1 ≤ t ∧ t^32 ≤ L ∧ 0 < R ∧ R ≤ L ∧ bulkRate Q R + 4 * coefficient Q J / t ≤ 1/8

def failureLoss (r : ℝ) (s : α → Site L) (Q m : ℕ) :=
  worst r (univ : Finset α) *
    (if Crowded s Q then exceptionRate D S r s Q m else overhead S)

omit [NeZero L] in
theorem loss_pos (hp : 0 < r) (s : α → Site L) (Q m : ℕ) :
    0 ≤ failureLoss D S r s Q m := by
  refine mul_nonneg (universal_pos hp _) ?_
  split
  · exact Weighted.event_nonneg _ _
  exact (overhead_pos _).le

theorem over_renewal (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2) (hq : ∀ z, |q z| ≤ 1) :
    renewal D S q ≤ worst r (univ : Finset α) := by
  rw [← blend_const S ι (worst r (univ : Finset α))]
  refine Weighted.eval_mono _ fun a _ => ?_
  have hh := energy_worst D S hs hb (c := a.1) (P := marks a.2) rfl hr hp (by linarith) hq
  refine hh.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (subset_univ _))) (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem totalBill_lower (Q J N m t L : ℕ) (R f : ℝ) {X E : ℝ}
    (hX : 0 ≤ X) (hE : 0 ≤ E) : E ≤ totalBill Q J N m t L R f X E := by
  have := basicFee_pos Q J N m L
  have ht := price_pos Q J N
  have hu := spending_pos Q J m t L R
  unfold totalBill
  exact (le_mul_of_one_le_left hE (by norm_num : (1:ℝ) ≤ 4)).trans
    (le_add_of_nonneg_left (by positivity))

omit [NeZero L] in
theorem marked_factor (hr : ∀ z, S.p z = r) (hp : 0 < r) (hQ : Crowded s Q) :
    overhead S ≤ (Q * (L:ℝ)^3) * r + 1 := by
  simp only [overhead,hr,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (crowded_card hQ univ) hp.le) le_rfl

end Mott.Wind.Resolvent
