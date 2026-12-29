module

public import Sweep.LiveRenew
public import Sweep.ChainConstant

/-! # Constant-current trace estimate for the pin-averaged law -/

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

omit [Fintype α] in
theorem live_principal (hr : ∀ z, S.p z = r) (B : Finset α) :
    Sweep.Chain.principal B (1-r) = principal S r B := by
  have hm : flow S.p B = (#B:ℝ) * r := by
    simp only [flow,hr,sum_const,nsmul_eq_mul]
  rw [Sweep.Chain.principal,principal,Sweep.Chain.drift,Sweep.Chain.unitMass,hm,Fintype.card_coe]
  simp only [sub_sub_cancel,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

def Lifted (q p : α → ℝ) (L : ℕ) :=
  ∀ c z, |q z| ≤ 1 ∧ ∃ i : ℤ, q z = p (D.run c z) - p z + L * (i:ℝ)

omit [Fintype α] [Fintype ι] in
theorem live_lift {p : α → ℝ} (hl : Lifted D q p L) (B : Finset α) (c : Toss ι) :
    Lift (live D B c) (datum B q) (datum B p) L := by
  intro x y hxy
  by_cases ht : D.run c x = y.val
  · unfold datum
    rw [← ht]
    exact hl c x
  by_cases hu : D.run (complement D B c) x = y.val
  · unfold datum
    rw [← hu]
    exact hl (complement D B c) x
  simp [live,wire,ht,hu] at hxy

theorem live_trace_bound [NeZero L] (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hl : 2 ≤ L) {s : B → Sweep.Site L} {b : Sweep.Site L → B}
    (hg : Compare (live D B c) s b Q) {p : α → ℝ} (hf : Lifted D q p L) :
    (kernelTrace D S B q - principal S r B * flow q B)^2 ≤
      traceBill s Q (datum B q) := by
  have ht := hg.constant (live_markov D hb hc) (live_lift D hf _ c)
    hl (renewal_matrix D S hs hb hc hr) (by linarith) (by linarith)
  rwa [live_trace D S hs hc,live_principal S hr,datum_sum] at ht

end Mott.Wind.Resolvent
