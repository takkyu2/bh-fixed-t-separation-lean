module

public import Sweep.TicketGrid

/-! # Averaging each term of the comparison over the location of the test cube -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512


variable {L J p : ℕ} [NeZero L] {h t r : ℝ}

open Tip Atlas BoxGrid
variable {H C k m l : ℕ} {ℓ : Layout H} {Z δ ξ : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) h t)

theorem mean_overlap (hl : l ≤ ℓ.d) (C k : ℕ) :
    (P.draw (ℓ.Index l)).eval (fun z => z.1.overlap C k (ℓ.area L l z.2)) =
      P.law.eval (fun q => q.overlap C k (ℓ.whole L)) := by
  rw [MeshLaw.draw,Weighted.paired_eval]
  refine P.law.eval_congr fun q _ => ?_
  simp only [Tip.overlap,probe_eval]
  exact Layout.area_plot L hl _

theorem mean_mass (ℓ : Layout H) (l m : ℕ) :
    (P.draw (ℓ.Index l)).eval (fun z => z.1.localMass m (ℓ.area L l z.2)) =
      P.law.eval (fun q => mass m q.2) := by
  rw [MeshLaw.draw,Weighted.paired_eval,Weighted.eval_swap]
  have he (i) := mass_mean P (A := ℓ.area L l i) (boxLaw_total _ _ _) m
  simp_rw [he]
  exact Weighted.const_eval _ (unif_total _) _

theorem mean_mixed (ℓ : Layout H) (l m : ℕ) :
    (P.draw (ℓ.Index l)).eval (fun z =>
      z.1.localMass m (ℓ.area L l z.2)*gramMass z.1.2) =
      P.law.eval (fun q => mass m q.2*gramMass q.2) := by
  rw [MeshLaw.draw,Weighted.paired_eval,Weighted.eval_swap]
  have he (i) := mass_weight P (A := ℓ.area L l i) gram_conj (boxLaw_total _ _ _) m
  simp_rw [he]
  exact Weighted.const_eval _ (unif_total _) _

theorem mixed_le (m : ℕ) (b : ℝ) :
    P.law.eval (fun q => mass m q.2 * gramMass q.2) ≤
      b*P.law.eval (fun q => gramMass q.2) + P.law.eval (fun q => |mass m q.2 - b|) := by
  rw [← Weighted.eval_mul,← Weighted.eval_add]
  refine P.law.eval_mono fun q _ => ?_
  rw [← sub_le_iff_le_add',← sub_mul]
  exact (le_abs_self _).trans (by
    rw [abs_mul,abs_of_nonneg (gram_unit q.2).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (gram_unit q.2).2)

theorem averaged_local (hl : l ≤ ℓ.d) (C : ℕ) (hm : m ≤ k) (hz : 0 < Z) (b : ℝ) :
    4*b*P.law.eval (fun q => q.overlap C k (ℓ.whole L)) ≤
      b^2*((P.draw (ℓ.Index l)).eval (fun z =>
        (z.1.buffer m Z (ℓ.area L l z.2))⁻¹*z.1.sumLink C k (ℓ.area L l z.2)) +
        P.law.eval (fun q => mass m q.2)) +
      2*(P.law.eval (fun q => mass m q.2 * gramMass q.2) + Z⁻¹) := by
  let Q := P.draw (ℓ.Index l)
  have he := Q.eval_mono (fun z _ => z.1.localized C hm hz (ℓ.area L l z.2) b)
  simp only [Weighted.eval_add,Weighted.eval_mul] at he
  rw [← mean_overlap P hl,← mean_mass P ℓ l,← mean_mixed P ℓ l]
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_of_le_one_right (inv_pos.mpr hz).le
      (Q.eval_upper (P.draw_total _) fun z _ => (gram_unit z.1.2).2)) _) zero_le_two) _)

end Mott.Marked
