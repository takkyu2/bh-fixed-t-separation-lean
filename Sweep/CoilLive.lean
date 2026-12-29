module

public import Sweep.IsleAverage
public import Sweep.CoilBill

/-! # The constant and centered parts of the marked lattice response -/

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

theorem live_linear (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) {b : Site L → B} (hg : Compare (live D B c) (place s B) b Q)
    (hJ : L ≤ 2^J) (hn : window Q L ≤ 2^N) (hl : spanFactor N ≤ L) (i : Axis) :
    (kernelTrace D S B (q₃ i) - principal S r B * flow (q₃ i) B)^2 ≤
      coilBill Q J N * (#B + chargeMass s q₃ B) := by
  have hh := hg.constant_linear (live_markov D hb hc) (live_cubic D hf B c) hJ hn hl i
    (renewal_matrix D S hs hb hc hr) (by linarith) (by linarith)
  rw [live_principal S hr,Fintype.card_coe] at hh
  unfold currents at hh
  rw [live_trace D S hs hc,datum_sum] at hh
  exact hh

theorem live_centered (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) {b : Site L → B} (hg : Compare (live D B c) (place s B) b Q)
    (i : Axis) :
    kernelEnergy D S B (centered S (q₃ i) B) ≤ 80 * (Q:ℝ)^3 * (#B + chargeMass s q₃ B) := by
  have hh := (live_cubic D hf B c).axis_budget (live_markov D hb hc) i
  rw [Fintype.card_coe] at hh
  exact (live_energy_bound D S hs hb hc hr hp hu hg (q₃ i)).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))

theorem live_shift_cost (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hn : 1 ≤ r * #B) (q : α → ℝ) :
    kernelEnergy D S B q ≤ kernelEnergy D S B (centered S q B) + 2 * flow q B ^ 2 := by
  have hv : 1 ≤ flow S.p B := by
    simp only [flow,hr,sum_const,nsmul_eq_mul]
    rwa [mul_comm]
  rw [centered_energy D S hs hb hc (fun x => Or.inr (hr x))]
  refine add_le_add le_rfl ?_
  rw [average,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le hv)]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (flow q B)),
    mul_nonneg hp.le (sq_nonneg (flow q B))]

end Mott.Wind.Resolvent
