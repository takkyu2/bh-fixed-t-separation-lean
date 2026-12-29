module

public import Sweep.PacketRare

/-! # Separating the errors with inverse length or inverse time gains -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

open Sweep.Chain TestSet Spray Mott.Wind.Scale
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
variable {L Q J N m t n k F H : ℕ} {η r W δ Z A f X Y R κ Λ : ℝ}
variable [NeZero L] {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ}

def packetPrice (L Q m : ℕ) (u : Cutoffs) (X : ℝ) :=
  islandPrice Q m * (L:ℝ)^3 + 2*(4/3 * ((4 * baseBudget L Q X +
    spending Q u.J m u.t L u.R) + 1))

theorem packet_plan (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (h : Adequate u L Q m F η) (hd : η ≤ r) (hu : r ≤ 1/2)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s Q m F) 0)
    (ht : 1 ≤ t) (hl : t^32 ≤ L) (hR : 0 < R) (hL : R ≤ L) (c : Toss ι) :
    let T := uniformPins α (h.density.trans_le hd) hu
    retainedLow D T R s q₃ ≤
      4 * partialMass R s q₃ univ + packetMean D T r R s q₃ m t +
      packetRate Q u.J t R * packetPrice L Q m u (baseMass s q₃ (D.run c)) + 1 := by
  intro T
  have hp := h.density.trans_le hd
  obtain ⟨hJ,_,_,hm,hQ,ht₀,hl₀,hR₀,hL₀,ha⟩ := h.usual.size
  have hs := covers_all D hp hu
  have hr : ∀ z, T.p z = r := fun _ => rfl
  have he := packet_rare D h hq hd hu ho
  have hc := base_charge D hf hq c
  have hv := retained_cost D T hs hb hr hp hu hf hJ ht₀ hl₀ hR₀ hL₀ ha hq hQ hm
  refine (packet_mean D T hs hb hr hp hu hf hJ ht hl hR hL hq hQ hm).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (packetRate_pos _ _ _ hR))) he)
  unfold packetPrice
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num)) le_rfl) he)
    (by norm_num))) zero_le_two)

end Mott.Wind.Resolvent
