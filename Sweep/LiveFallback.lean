module

public import Sweep.LiveWorst

/-! # A polynomial bound for the exceptional configurations -/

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

open Spray

variable (S : Spray α)

theorem trace_worst (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1) (hq : ∀ z, |q z| ≤ 1) :
    |kernelTrace D S B q| ≤ #B * (1/r + 1) := by
  rw [kernelTrace,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
  have ht : ∀ x, |source z x| ≤ 1 := fun x => by unfold source; split <;> norm_num
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq z)).trans
    (bias_bound D S hs hb hc hr hp hu ht hz)

def worst (r : ℝ) (B : Finset α) :=
  #B * (2 * (1/r + 1) + 1) + 2 * (#B * (1/r + 1)) ^ 2

theorem residual_worst (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1) (hq : ∀ z, |q z| ≤ 1) :
    residualCost D S q B ≤ 2 * flow q univ ^ 2 + worst r B := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) (trace_worst D S hs hb hc hr hp hu hq) 2
  rw [sq_abs] at ht
  unfold residualCost worst
  linarith only [energy_worst D S hs hb hc hr hp hu hq,ht,
    sq_nonneg (flow q B - (flow q univ - kernelTrace D S B q)),
    sq_nonneg (flow q univ + kernelTrace D S B q)]

def chargeCost (s : C → Sweep.Site L) (Q : ℕ) (q : α → ℝ) :=
  80 * (Q:ℝ)^3 * budget s (fun z => q z) + 2 * traceBill s Q (datum C q)

theorem residual_estimate [NeZero L] (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = C) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hl : 2 ≤ L) {s : C → Sweep.Site L} {b : Sweep.Site L → C}
    (hg : Compare (live D C c) s b Q) {p : α → ℝ} (hf : Lifted D q p L) :
    residualCost D S q C ≤ 2 * flow q univ ^ 2 + chargeCost s Q q := by
  unfold chargeCost
  linarith only [residual_compare D S hs hb hc hr q,
    live_energy_bound D S hs hb hc hr hp hu hg q,
    live_trace_bound D S hs hb hc hr hp hu hl hg hf]

end Mott.Wind.Resolvent
