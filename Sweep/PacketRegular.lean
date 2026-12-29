module

public import Sweep.PacketLive

/-! # Reduction of the large scale part of the marked current to three local fields -/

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


def packetRate (Q J t : ℕ) (R : ℝ) := 3*bulkRate Q R + 8*(cutFactor Q J / t)

theorem packetRate_pos (Q J t : ℕ) (hR : 0 < R) : 0 ≤ packetRate Q J t R := by
  have := cutFactor_nonneg Q J
  unfold packetRate bulkRate
  positivity

def packetTerms (r R : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) (m t : ℕ)
    (c : Toss ι) (P : Finset α) :=
  let B := mesh (D.run c) P
  let A := corePart D m B
  4 * partialMass R s q₃ (skipped D m c P) + 6 * partialMass R s q₃ (B \ A) +
    8 * partialMass R s (localPacket D r A c (t^32-1) q₃) A

omit [Fintype ι] in
theorem packetTerms_pos (r R : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) (m t : ℕ)
    (c : Toss ι) (P : Finset α) :
    4 * partialMass R s q₃ (skipped D m c P) ≤ packetTerms D r R s q₃ m t c P := by
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 6)
    (partial_nonnegative R s q₃ _))).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
        (partial_nonnegative R s _ _)))

theorem packet_regular (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L)
    (hR : 0 < R) (hL : R ≤ L) (hc : mesh (D.run c) P = B)
    (he : corePart D m B = C) (hn : 1 ≤ r * #C)
    {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q) :
    tested R s q₃ (account D S m c P) ≤
      4 * partialMass R s q₃ univ + packetTerms D r R s q₃ m t c P +
      packetRate Q J t R * (#C + chargeMass s q₃ C) := by
  subst C
  have hm := mesh_invariant (core_isolated D hc m).2.1
  have hd := packet_live D S hs hb hm hr hp hu hf hg hJ ht hl R
  have hh := bulk_sum D S hs hb hm hr hp hu hg hR hL hf
  have hv := partial_account_scan D S hs hb hr hp hu s q₃ R hc rfl hn
  have hw := mul_nonneg (by unfold bulkRate; positivity : 0 ≤ bulkRate Q R)
    (charge_pos s q₃ (corePart D m B))
  simp only [packetTerms,hc,packetRate]
  linarith only [hd,hh,hv,hw]

end Mott.Wind.Resolvent
