module

public import Sweep.QuartPlan

/-! # Absorption with the displacement and all low modes in a common norm -/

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

open Sweep.Current
variable {δ : ℝ} {i : Axis}

open Spray

variable (S : Spray α)


def upright (Q m L : ℕ) (R : ℝ) :=
  ((Q:ℝ) + 6144000 * (Q:ℝ)^2 * (m:ℝ)^2 + 3 * R^2 * (Q:ℝ)^2) * (L:ℝ)^3

theorem upright_pos (Q m L : ℕ) (R : ℝ) : 0 ≤ upright Q m L R := by
  unfold upright; positivity

def quartFee (Q J m t L : ℕ) (R δ f X : ℝ) :=
  4 * (δ*f^2 + X) + spending Q J m t L R + upright Q m L R

theorem quartFee_nn (Q J m t L : ℕ) (R f : ℝ) {X : ℝ} (hX : 0 ≤ X) (hδ : 0 ≤ δ) :
    0 ≤ quartFee Q J m t L R δ f X := by
  have := spending_pos Q J m t L R
  have ht := upright_pos Q m L R
  unfold quartFee
  positivity

set_option maxHeartbeats 500000 in
theorem quart_stop (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hq : Crowded s Q) (ha : QuartSize L Q J N m t R δ) (i : Axis) :
    (quartModes s q₃ R i ha.nonneg).weigh (quartCost D S m c P) ≤
    quartFee Q J m t L R δ (flow (q₃ i) univ) (chargeMass s q₃ univ) +
      350000 * worst r (univ : Finset α) * flag (outlier D (r/4096) s Q m c B) +
      (quartModes s q₃ R i ha.nonneg).mass B / 2 := by
  obtain ⟨hJ,hn,hl,hm,hQ,ht,ht',hR,hL,ht''⟩ := ha.size
  let C := corePart D m B
  have h₁ := isolated_rest D hc (core_isolated D hc m)
  have h₂ := primitive_vector (mesh_invariant h₁.2.1) (primitive_outside D hb hc hf hm)
    (hf.1 c) hq hQ
  have h₃ := mul_le_mul_of_nonneg_left (crowded_card hq (B \ C))
    (by positivity : 0 ≤ 6144000 * (Q:ℝ) * (m:ℝ)^2)
  have h₄ := charge_swap s q₃ (core_subset D m B)
  have h₅ := account_fold D S hs hb hr hp hu hf hJ ht ht' hR hL ht'' hq hQ hm hc
  have h₆ := quart_extra D S hs hb hc hr hp hu hf rfl ha i
  have h₇ := universal_pos hp (univ : Finset α)
  have h₈ := mul_le_mul_of_nonneg_left (large_outlier D hp s Q m c B) h₇
  have h₉ := mul_nonneg h₇ (flag_nonneg (outlier D (r/4096) s Q m c B))
  have hx := quart_full hq (fun j z => (hf.2 j c z).1) R i ha.nonneg B
  have hy := quart_single s q₃ R i ha.nonneg B
  have hz := (quartModes s q₃ R i ha.nonneg).nonneg B
  rw [quart_decompose]
  unfold quartFee upright
  linarith only [h₂,h₃,h₄,h₅,h₆,h₈,h₉,hx,hy,hz,crowded_card hq C,
    show 0 ≤ 6144000 * (Q:ℝ)^2 * (m:ℝ)^2 * (L:ℝ)^3 by positivity,
    show 0 ≤ R^2 * (Q:ℝ)^2 * (L:ℝ)^3 by positivity,
    show 0 ≤ Q * (L:ℝ)^3 by positivity]

end Mott.Wind.Resolvent
