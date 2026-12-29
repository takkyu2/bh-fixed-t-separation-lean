module

public import Sweep.PacketRegular

/-! # Bounds on the complement of the comparison event and on small retained islands -/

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

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)


def islandPrice (Q m : ℕ) := Q + 12288000 * (Q:ℝ)^2 * (m:ℝ)^2

theorem islandPrice_pos (Q m : ℕ) : 0 ≤ islandPrice Q m := by
  unfold islandPrice
  positivity

omit [Fintype ι] in
theorem packet_island (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (hQ : 1 ≤ Q) (hm : 8*m+3 ≤ L)
    (hc : mesh (D.run c) P = B) :
    #(corePart D m B) + chargeMass s q₃ (corePart D m B) ≤
      islandPrice Q m * (L:ℝ)^3 + 2 * chargeMass s q₃ B := by
  have hi := mesh_invariant (isolated_rest D hc (core_isolated D hc m)).2.1
  have hw := (primitive_vector hi (primitive_outside D hb hc hf hm) (hf.1 c) hq hQ).trans
    (mul_le_mul_of_nonneg_left (crowded_card hq _) (by positivity))
  have ht := charge_swap s q₃ (core_subset D m B)
  unfold islandPrice
  linarith only [hw,ht,crowded_card hq (corePart D m B)]

theorem packet_all (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L)
    (hR : 0 < R) (hL : R ≤ L) (hq : Crowded s Q) (hQ : 1 ≤ Q) (hm : 8*m+3 ≤ L)
    (hc : mesh (D.run c) P = B) :
    tested R s q₃ (account D S m c P) ≤
      4 * partialMass R s q₃ univ + packetTerms D r R s q₃ m t c P +
      packetRate Q J t R * (islandPrice Q m * (L:ℝ)^3 + 2 * chargeMass s q₃ B) +
      48018 * worst r (univ : Finset α) * flag (outlier D r s Q m c B) := by
  have hh := packetTerms_pos D r R s q₃ m t c P
  have hi := packet_island D hb hf hq hQ hm hc
  have hv := packetRate_pos Q J t hR
  have hd := mul_nonneg hv ((add_nonneg (Nat.cast_nonneg _)
    (charge_pos s q₃ (corePart D m B))).trans hi)
  by_cases ho : outlier D r s Q m c B
  · rw [flag_one ho,mul_one]
    linarith only [partial_account_exception D S hs hb hr hp hu hf R m c P,hh,hd]
  rw [flag_zero ho,mul_zero,add_zero]
  by_cases he : corePart D m B = ∅
  · linarith only [partial_account_vacant D S s q₃ R hc he,hh,hd]
  obtain ⟨hn,b,hg⟩ := of_not_not fun h => ho ⟨he,h⟩
  exact (packet_regular D S hs hb hr hp hu hf hJ ht hl hR hL hc rfl hn hg).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hv))

end Mott.Wind.Resolvent
