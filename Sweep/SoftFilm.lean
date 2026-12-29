module

public import Sweep.SoftScale
public import Sweep.PinMesh

/-! # A single renewal estimate for all physical winding cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} {r w h : ℝ}


variable [NeZero K] (B : Book τ L K n m p d)

variable [NeZero p] [Fintype τ] [DecidableEq τ]

def filmRenewal (J : ℕ) (i : Axis) :=
  (spool B.slots B.z).eval fun π =>
    renewal (B.contacts.circuit (B.straight π)) (scale (row p n m) J) (disp B i)

theorem film_estimate {J : ℕ} (hj : p ≤ 2^J) (i : Axis) :
    (L:ℝ)^2 * (spool B.slots B.z).eval (fun π =>
      self (filmD B.slots (seam i) B.z) (dial π)) ≤ filmRenewal B J i := by
  rw [← B.align_law,← Weighted.eval_mul,filmRenewal,← Weighted.positive_eval,
    ← Weighted.positive_eval _ (fun π =>
      renewal (B.contacts.circuit (B.straight π)) (scale (row p n m) J) (disp B i))]
  refine Weighted.eval_mono _ fun π hπ => ?_
  have hf := (B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)).follows
  have ha := sparse_bound (B.contacts.circuit (B.straight π)) (T := row p n m)
    (fun c => by rw [Contacts.circuit_run]; exact row_hits _) (row_card.trans_le hj) (disp B i)
  refine le_trans (le_of_eq ?_) ha
  rw [← Weighted.eval_mul]
  exact Weighted.eval_congr _ fun c _ => by
    rw [Contacts.circuit_run,self_disp B (B.contacts.change_follows _ hf)]

end Mott.Wind.Resolvent
