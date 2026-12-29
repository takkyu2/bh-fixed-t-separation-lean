module

public import Sweep.MarkLocal

/-! # An exact two-moment identity with only short-cycle defects -/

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

def account (Q : ℕ) (c : Toss ι) (P : Finset α) (q : α → ℝ) :=
  let B := mesh (D.run c) P
  let A := corePart D Q B
  kernelEnergy D S A q +
    2 * flow q B * (flow q univ - flow q (skipped D Q c P) - kernelTrace D S A q) -
      flow q B ^ 2

theorem marked_identity (hs : Covers D S) (hb : D.Built) (hr : ∀ z, S.p z = r)
    (Q : ℕ) (q : α → ℝ) :
    ((blend ι S).eval fun a =>
      arcPower (D.run a.1) (marks a.2) (masked D Q q (kept D a)) + flow q (kept D a)^2) =
    ((blend ι S).eval fun a => account D S Q a.1 (marks a.2) q) := by
  have h₁ := all_first D S hs (flow q) (masked D Q q)
  have h₂ := all_second D S hs (fun _ => 1) (masked D Q q)
  let u := fun (a : Toss ι × Toss α) C => flow (masked D Q q (kept D a ∪ C)) C
  let Y := fun (a : Toss ι × Toss α) =>
    ∑ C ∈ dark (D.run a.1) (marks a.2), u a C ^ 2
  change _ = (blend ι S).eval (fun a => ∑ C ∈ dark (D.run a.1) (marks a.2),
    flow q (kept D a ∪ C) * u a C) at h₁
  simp only [one_mul] at h₂
  change _ = (blend ι S).eval (fun a => arcPower (D.run a.1) (marks a.2)
    (masked D Q q (kept D a)) + 2 * Y a) at h₂
  have he (a : Toss ι × Toss α) :
      account D S Q a.1 (marks a.2) q =
        kernelEnergy D S (kept D a) (masked D Q q (kept D a)) -
        2 * (flow q (kept D a) * kernelTrace D S (kept D a) (masked D Q q (kept D a))) +
        2 * (∑ C ∈ dark (D.run a.1) (marks a.2), flow q (kept D a ∪ C) * u a C) -
        2 * Y a + flow q (kept D a)^2 := by
    dsimp only [account,Y,u,kept]
    rw [core_energy D S hs hb rfl hr,core_trace D S hs hb rfl hr,masked_cross]
    ring
  simp only [he,Weighted.eval_add,Weighted.eval_sub,Weighted.eval_mul] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem mark_power (hs : Covers D S) (hb : D.Built) (hr : ∀ z, S.p z = r)
    (Q : ℕ) (q : α → ℝ) :
    ((blend ι S).eval fun a => flow q (kept D a)^2) ≤
    ((blend ι S).eval fun a => account D S Q a.1 (marks a.2) q) := by
  rw [← marked_identity D S hs hb hr]
  exact Weighted.eval_mono _ fun a _ => le_add_of_nonneg_left
    (sum_nonneg fun _ _ => sq_nonneg _)

end Mott.Wind.Resolvent
