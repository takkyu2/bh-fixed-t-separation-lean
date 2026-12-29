module

public import Sweep.CoilJoint

/-! # Combining the exceptional and regular contributions on every actual wiring -/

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

theorem joint_parts (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (hn : window Q L ≤ 2^N)
    (hl : spanFactor N ≤ L) (hm : 8*m+3 ≤ L) (i : Axis) :
    let A := corePart D m B
    jointValue D S (q₃ i) B ≤
      6 * flow (q₃ i) univ ^ 2 + 4 * smallCost (B \ A) m +
      price Q J N * (#A + chargeMass s q₃ A) +
      4 * worst r (univ : Finset α) * flag (outlier D r s Q m c B) := by
  dsimp only
  have hh := price_pos Q J N
  have hz := charge_pos s q₃ (corePart D m B)
  have ht : 0 ≤ smallCost (B \ corePart D m B) m := by unfold smallCost; positivity
  have hq := fun z => (hf.2 i c z).1
  by_cases ho : outlier D r s Q m c B
  · rw [flag_one ho,mul_one]
    linarith only [joint_rare D S hs hb hc hr hp hu hq,ht,
      mul_nonneg hh (add_nonneg (Nat.cast_nonneg #(corePart D m B)) hz)]
  rw [flag_zero ho,mul_zero,add_zero]
  have hi := core_isolated D hc m
  have he := joint_small D S hs hb hc hr hi (outside_small D hb hc hf hm i) hq
  by_cases h : corePart D m B = ∅
  · rw [h] at he ⊢
    simp only [jointValue,kernelEnergy,residualCost,flow,kernelTrace,sum_empty] at he
    simp only [jointValue,kernelEnergy,residualCost,flow,kernelTrace,charge_empty,card_empty,
      Nat.cast_zero,add_zero,mul_zero]
    linarith only [he,sq_nonneg (∑ x, q₃ i x)]
  obtain ⟨h',b,hg⟩ := of_not_not fun hh => ho ⟨h,hh⟩
  linarith only [he,joint_regular D S hs hb (mesh_invariant hi.2.1) hr hp hu hf hg hJ hn hl h' i]

def basicFee (Q J N m L : ℕ) :=
  (4 * (4 + 10 * (m:ℝ)^2) * Q +
    price Q J N * (Q + 12288000 * (Q:ℝ)^2 * (m:ℝ)^2)) * (L:ℝ)^3

theorem basicFee_pos (Q J N m L : ℕ) : 0 ≤ basicFee Q J N m L := by
  have := price_pos Q J N
  unfold basicFee
  positivity

theorem joint_each (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (hn : window Q L ≤ 2^N)
    (hl : spanFactor N ≤ L) (hm : 8*m+3 ≤ L) (hq : Crowded s Q) (hQ : 1 ≤ Q) (i : Axis) :
    jointValue D S (q₃ i) B ≤
      (6 * flow (q₃ i) univ ^ 2 + basicFee Q J N m L) +
      (2 * price Q J N) * chargeMass s q₃ B +
      4 * worst r (univ : Finset α) * flag (outlier D r s Q m c B) := by
  refine (joint_parts D S hs hb hc hr hp hu hf hJ hn hl hm i).trans (add_le_add ?_ le_rfl)
  let A := corePart D m B
  have hi := isolated_rest D hc (core_isolated D hc m)
  have ha := (primitive_vector (mesh_invariant hi.2.1) (primitive_outside D hb hc hf hm)
    (hf.1 c) hq hQ).trans (mul_le_mul_of_nonneg_left (crowded_card hq (B \ A)) (by positivity))
  have hh := (charge_swap s q₃ (core_subset D m B)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha zero_le_two))
  have ht : smallCost (B \ A) m ≤ Q * (L:ℝ)^3 * (4+10*(m:ℝ)^2) :=
    mul_le_mul_of_nonneg_right (crowded_card hq _) (by positivity)
  have he := mul_le_mul_of_nonneg_left (add_le_add (crowded_card hq A) hh) (price_pos Q J N)
  unfold basicFee
  linarith only [he,ht]

end Mott.Wind.Resolvent
