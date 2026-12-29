module

public import Sweep.SoftFlux
public import Sweep.SoftCurrent

/-! # Green identity for the nonuniformly attenuated walk on retained wires -/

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


open Spray

variable (S : Spray α)

def stepDiff (f : Perm α) (u : α → ℝ) (z : α) := u (f z) - (1-S.p z) * u z

def leak (z : α) := S.p z * (2 - S.p z)

omit [Fintype α] in
theorem leak_nonneg (z : α) : 0 ≤ leak S z :=
  mul_nonneg (S.bounds z).1 (by have := (S.bounds z).2; linarith)

def action (f : Perm α) (B : Finset α) (u : α → ℝ) :=
  (∑ z ∈ B, stepDiff S f u z ^ 2) + ∑ z ∈ B, leak S z * u z ^ 2

omit [Fintype α] in
theorem action_nonneg (f : Perm α) (B : Finset α) (u : α → ℝ) :
    0 ≤ action S f B u :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun z _ => mul_nonneg (leak_nonneg S z) (sq_nonneg _))

theorem green (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) {u : α → ℝ} (hu : Flat D B c u) :
    ∑ z ∈ B, stepDiff S (D.run c) (incoming D S B q) z * u (D.run c z) =
    ∑ z ∈ B, q z * u (D.run c z) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  have h := weak_law D S hs hb hc q hu
  rw [← neg_eq_zero,← sum_neg_distrib]
  refine Eq.trans (sum_congr rfl fun z _ => ?_) h
  unfold stepDiff imbalance biasIn
  ring

theorem integration (hc : mesh f P = B) (u : α → ℝ) :
    action S f B u = 2 * ∑ z ∈ B, stepDiff S f u z * u (f z) := by
  have h := rotate hc (fun z => u z ^ 2)
  rw [action,← sub_eq_zero,← add_zero (_-_),← sub_self (∑ z ∈ B, u z ^ 2)]
  conv_rhs => rw [sub_self]
  conv_lhs => rhs; lhs; rw [← h]
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_eq_zero fun z _ => by unfold stepDiff leak; ring

theorem incoming_dissipation (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) :
    action S (D.run c) B (incoming D S B q) =
      2 * ∑ z ∈ B, q z * incoming D S B q (D.run c z) := by
  rw [integration S hc,green D S hs hb hc q (flat_incoming D S hs hb hc q)]

theorem energy_identity (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) :
    kernelEnergy D S B q =
    (∑ z ∈ B, (q z - stepDiff S (D.run c) (incoming D S B q) z) ^ 2) +
      ∑ z ∈ B, leak S z * incoming D S B q z ^ 2 := by
  have h := incoming_dissipation D S hs hb hc q
  unfold action at h
  rw [kernelEnergy,← sub_eq_zero,← add_zero (_-_),← sub_eq_zero.mpr h]
  conv_rhs => rw [sub_eq_zero.mpr h]
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_eq_zero fun z _ => by unfold stepDiff biasIn; ring

theorem kernel_nonneg (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) : 0 ≤ kernelEnergy D S B q := by
  rw [energy_identity D S hs hb hc]
  exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun z _ => mul_nonneg (leak_nonneg S z) (sq_nonneg _))

end Mott.Wind.Resolvent
