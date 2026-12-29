module

public import Sweep.MarkMask

/-! # Localization of both renewal coefficients on the large components -/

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

open Spray

variable (S : Spray α)

theorem congr_energy (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hqd : ∀ x ∈ B, q x = d x) :
    kernelEnergy D S B q = kernelEnergy D S B d := by
  have hd : Solves D S B c q (incoming D S B d) := by
    refine ⟨flat_incoming D S hs hb hc d,fun a h => ?_⟩
    rw [green D S hs hb hc d h]
    exact sum_congr rfl fun x hx => by rw [hqd x hx]
  refine sum_congr rfl fun x hx => ?_
  rw [biasIn,biasIn,hqd x hx,unique_of_solves D S hs hc (solves D S hs hb hc q) hd hx]

theorem core_energy (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (Q : ℕ) (q : α → ℝ) :
    kernelEnergy D S B (masked D Q q B) = kernelEnergy D S (corePart D Q B) q := by
  have hi := core_isolated D hc Q
  rw [energy_add D S hs hb hc hr hi,congr_energy D S hs hb (mesh_invariant hi.2.1)
    (q := masked D Q q B) (d := q) (fun x hx => ite_eq_left hx),add_eq_right]
  unfold kernelEnergy
  exact sum_eq_zero fun x hx => by simp [masked,(mem_sdiff.mp hx).2]

theorem core_trace (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (Q : ℕ) (q : α → ℝ) :
    kernelTrace D S B (masked D Q q B) = kernelTrace D S (corePart D Q B) q := by
  rw [trace_add D S hs hb hc hr (core_isolated D hc Q)]
  unfold kernelTrace
  rw [sum_eq_zero (s := B \ corePart D Q B) (f := fun z =>
    masked D Q q B z * biasIn D S (B \ corePart D Q B) (source z) z)
    (fun x hx => by simp [masked,(mem_sdiff.mp hx).2]),zero_add]
  exact sum_congr rfl fun x hx => by simp [masked,hx]

end Mott.Wind.Resolvent
