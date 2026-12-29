module

public import Sweep.IsleWorst

/-! # An explicit finite event for the failure of spatial comparison -/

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

def outlier (r : ℝ) (s : α → Site L) (Q m : ℕ) (c : Toss ι) (B : Finset α) :=
  let A := corePart D m B
  A ≠ ∅ ∧ ¬ (1 ≤ r * #A ∧ ∃ b : Site L → A, Compare (live D A c) (place s A) b Q)

def driftOverhead (Q J t L : ℕ) := (3 * Q + 4 * background Q J t) * (L:ℝ)^3

theorem driftOverhead_pos (Q J t L : ℕ) : 0 ≤ driftOverhead Q J t L := by
  have := background_pos Q J t
  unfold driftOverhead
  positivity

theorem account_all (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L)
    (hR : 0 < R) (hL : R ≤ L) (ha : bulkRate Q R + 4 * coefficient Q J / t ≤ 1/8)
    (hc : mesh (D.run c) P = B) (m : ℕ) :
    tested R s q₃ (account D S m c P) ≤
      4 * chargeMass s q₃ univ + 4 * chargeMass s q₃ (skipped D m c P) +
      7 * chargeMass s q₃ (B \ corePart D m B) + chargeMass s q₃ B / 4 +
      driftOverhead Q J t L +
      48018 * worst r (univ : Finset α) * flag (outlier D r s Q m c B) := by
  have hw := universal_pos hp (univ : Finset α)
  have hb' := charge_pos s q₃ B
  have hc' := charge_pos s q₃ (B \ corePart D m B)
  have hd := driftOverhead_pos Q J t L
  by_cases ho : outlier D r s Q m c B
  · rw [flag_one ho,mul_one]
    linarith only [account_exception D S hs hb hr hp hu hf R m c P,hb',hc',hd]
  rw [flag_zero ho,mul_zero,add_zero]
  by_cases he : corePart D m B = ∅
  · linarith only [account_vacant D S s q₃ R hc he,hb',hc',hd]
  obtain ⟨hn,b,hg⟩ := of_not_not fun h => ho ⟨he,h⟩
  exact account_regular D S hs hb hr hp hu hf hJ ht hl hR hL ha hc rfl hn hg

end Mott.Wind.Resolvent
