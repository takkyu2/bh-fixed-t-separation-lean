module

public import Sweep.MarkCompare

/-! # A size-only estimate on every exceptional choice of marks -/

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

theorem mark_worst (hs : Covers D S) (hb : D.Built) (hr : ∀ z, S.p z = r)
    (hp : 0 < r) (hu : r ≤ 1/2) (c : Toss ι) (P : Finset α) (hq : ∀ z, |q z| ≤ 1)
    (Q : ℕ) :
    account D S Q c P q ≤
      4 * flow q univ^2 + 4 * flow q (skipped D Q c P)^2 + worst r (univ : Finset α) := by
  let B := mesh (D.run c) P
  let A := corePart D Q B
  have hm : mesh (D.run c) A = A := mesh_invariant (core_isolated D (c := c) (P := P) rfl Q).2.1
  have he := energy_worst D S hs hb hm hr hp (by linarith only [hu]) hq
  have ht := pow_le_pow_left₀ (abs_nonneg _) (trace_worst D S hs hb hm hr hp
    (by linarith only [hu]) hq) 2
  rw [sq_abs] at ht
  have hn : (#A:ℝ) ≤ #(univ : Finset α) := by exact_mod_cast card_le_card (subset_univ A)
  have hw : worst r A ≤ worst r (univ : Finset α) := by unfold worst; gcongr
  dsimp only [account]
  unfold worst at hw ⊢
  linarith only [he,ht,hw,sq_nonneg (flow q B - 4*flow q univ),
    sq_nonneg (flow q B + 4*flow q (skipped D Q c P)),
    sq_nonneg (flow q B + 2*kernelTrace D S A q)]

end Mott.Wind.Resolvent
