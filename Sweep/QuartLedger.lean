module

public import Sweep.QuartChange

/-! # A weighted second moment identity for the total retained current -/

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


variable (G : TestSet α) {m : ℕ} {r : ℝ}

open Spray

variable (S : Spray α)

def quartCost (m : ℕ) (c : Toss ι) (P : Finset α) (q : α → ℝ) :=
  account D S m c P q + 5 * kernelEnergy D S (corePart D m (mesh (D.run c) P)) q

theorem quart_identity (hs : Covers D S) (hb : D.Built) (hr : ∀ z, S.p z = r)
    (w : Finset α → ℝ) (m : ℕ) (q : α → ℝ) :
    ((blend ι S).eval fun a => w (kept D a) *
      (flow q (kept D a)^2 + 6 * arcPower (D.run a.1) (marks a.2) (masked D m q (kept D a)))) =
      ((blend ι S).eval fun a => w (kept D a) * quartCost D S m a.1 (marks a.2) q +
        ∑ C ∈ dark (D.run a.1) (marks a.2), quartShift D m w (kept D a) C q) := by
  have h₁ := all_first D S hs (fun B => w B * flow q B) (masked D m q)
  have h₂ := all_second D S hs w (masked D m q)
  let u := fun (a : Toss ι × Toss α) C => flow (masked D m q (kept D a ∪ C)) C
  let Y := fun (a : Toss ι × Toss α) =>
    ∑ C ∈ dark (D.run a.1) (marks a.2), w (kept D a ∪ C) * u a C ^ 2
  let H := fun (a : Toss ι × Toss α) =>
    ∑ C ∈ dark (D.run a.1) (marks a.2),
      (w (kept D a ∪ C) * flow q (kept D a ∪ C)) * u a C
  let Z := fun (a : Toss ι × Toss α) =>
    arcPower (D.run a.1) (marks a.2) (masked D m q (kept D a))
  change _ = (blend ι S).eval H at h₁
  change _ = (blend ι S).eval (fun a => w (kept D a) * Z a + 2 * Y a) at h₂
  have he (a : Toss ι × Toss α) :
      w (kept D a) * quartCost D S m a.1 (marks a.2) q +
        (∑ C ∈ dark (D.run a.1) (marks a.2), quartShift D m w (kept D a) C q) =
      w (kept D a) * (flow q (kept D a)^2 + 6 * Z a) +
        6 * (w (kept D a) * kernelEnergy D S (kept D a) (masked D m q (kept D a))) -
        6 * (w (kept D a) * Z a + 2 * Y a) -
        2 * ((w (kept D a) * flow q (kept D a)) *
          kernelTrace D S (kept D a) (masked D m q (kept D a))) +
        2 * H a := by
    dsimp only [quartCost,account,Y,H,u,kept]
    rw [core_energy D S hs hb rfl hr,core_trace D S hs hb rfl hr,
      quart_shift_sum D a.1 (marks a.2) w m q]
    ring
  simp only [he,Weighted.eval_add,Weighted.eval_sub,Weighted.eval_mul] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Mott.Wind.Resolvent
