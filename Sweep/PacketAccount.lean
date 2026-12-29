module

public import Sweep.IsleAverage

/-! # Keeping the frequency window in the marked second moment identity -/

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


theorem partial_account_scan (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (s : α → Site L) (q₃ : Axis → α → ℝ) (R : ℝ)
    (hc : mesh (D.run c) P = B) (he : corePart D m B = C) (hn : 1 ≤ r * #C) :
    tested R s q₃ (account D S m c P) ≤
      tested R s q₃ (fun q => kernelEnergy D S C (centered S q C)) +
        4 * partialMass R s q₃ univ + 4 * partialMass R s q₃ (skipped D m c P) +
        6 * partialMass R s q₃ (B \ C) + 4 * partialMass R s (tiltVector D S r C q₃) C := by
  subst B C
  simp only [partialMass,tested,← scan_mul,← scan_add]
  refine scan_mono fun i k e => ?_
  rw [← modeR_tilt]
  exact mark_compare D S hs hb hr hp hu c P _ hn

theorem partial_account_exception (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (R : ℝ) (m : ℕ) (c : Toss ι) (P : Finset α) :
    tested R s q₃ (account D S m c P) ≤
      4 * partialMass R s q₃ univ + 4 * partialMass R s q₃ (skipped D m c P) +
      48018 * worst r (univ : Finset α) := by
  apply le_trans _ (add_le_add le_rfl (scan_const L R (universal_pos hp _)))
  simp only [partialMass,tested,← scan_mul,← scan_add]
  exact scan_mono fun i k e => mark_worst D S hs hb hr hp hu c P
    (modeR_size s (fun z => (hf.2 i c z).1) k e) m

theorem partial_account_vacant (s : α → Site L) (q₃ : Axis → α → ℝ) (R : ℝ)
    (hc : mesh (D.run c) P = B) (he : corePart D m B = ∅) :
    tested R s q₃ (account D S m c P) ≤
      4 * partialMass R s q₃ univ + 4 * partialMass R s q₃ (skipped D m c P) := by
  simp only [partialMass,tested,← scan_mul,← scan_add]
  refine scan_mono fun i k e => ?_
  suffices ∀ q : α → ℝ, account D S m c P q ≤
      4 * flow q univ ^ 2 + 4 * flow q (skipped D m c P)^2 from this _
  intro q
  simp only [account,hc,he,kernelEnergy,kernelTrace,sum_empty]
  linarith only [sq_nonneg (flow q B - 2 * flow q univ),
    sq_nonneg (flow q B + 2 * flow q (skipped D m c P)),sq_nonneg (flow q univ),
    sq_nonneg (flow q (skipped D m c P))]

end Mott.Wind.Resolvent
