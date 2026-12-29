module

public import Sweep.MarkSwap
public import Sweep.MarkBulk

/-! # The retained spatial current account on a compared component -/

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

theorem account_scan (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (s : α → Site L) (q₃ : Axis → α → ℝ) (R : ℝ)
    (hc : mesh (D.run c) P = B) (he : corePart D m B = C) (hn : 1 ≤ r * #C) :
    tested R s q₃ (account D S m c P) ≤
      tested R s q₃ (fun q => kernelEnergy D S C (centered S q C)) +
        4 * chargeMass s q₃ univ + 4 * chargeMass s q₃ (skipped D m c P) +
        6 * chargeMass s q₃ (B \ C) + 4 * chargeMass s (tiltVector D S r C q₃) C := by
  subst B C
  apply le_trans _ (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (partial_le R _ _ _) (by norm_num)))
    (mul_le_mul_of_nonneg_left (partial_le R _ _ _) (by norm_num)))
    (mul_le_mul_of_nonneg_left (partial_le R _ _ _) (by norm_num)))
    (mul_le_mul_of_nonneg_left (partial_le R _ _ _) (by norm_num)))
  simp only [partialMass,tested,← scan_mul,← scan_add]
  refine scan_mono fun i k e => ?_
  rw [← modeR_tilt]
  exact mark_compare D S hs hb hr hp hu c P _ hn

theorem account_regular (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L)
    (hR : 0 < R) (hL : R ≤ L) (ha : bulkRate Q R + 4 * coefficient Q J / t ≤ 1/8)
    (hc : mesh (D.run c) P = B) (he : corePart D m B = C) (hn : 1 ≤ r * #C)
    {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q) :
    tested R s q₃ (account D S m c P) ≤
      4 * chargeMass s q₃ univ + 4 * chargeMass s q₃ (skipped D m c P) +
      7 * chargeMass s q₃ (B \ C) + chargeMass s q₃ B / 4 +
      (3 * Q + 4 * background Q J t) * (L:ℝ)^3 := by
  subst C
  have hm := mesh_invariant (core_isolated D hc m).2.1
  have hd := live_spatial D S hs hb hm hr hp hu hf hg hJ ht hl
  have hh := bulk_sum D S hs hb hm hr hp hu hg hR hL hf
  have hw := mul_le_mul_of_nonneg_right ha (charge_pos s q₃ (corePart D m B))
  rw [mul_div_assoc] at hw
  have hx := hg.count
  rw [Fintype.card_coe] at hx
  have hv : bulkRate Q R ≤ 1 := by
    have h := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (coefficient_pos Q J))
      (Nat.cast_nonneg (α := ℝ) t)
    linarith only [h,ha]
  have hy := (mul_le_of_le_one_left (Nat.cast_nonneg _) hv).trans hx
  have hz := charge_swap s q₃ (core_subset D m B)
  have hu' := charge_pos s q₃ (B \ corePart D m B)
  linarith only [account_scan D S hs hb hr hp hu s q₃ R hc rfl hn,hd,hh,hw,hy,hz,hu']

end Mott.Wind.Resolvent
