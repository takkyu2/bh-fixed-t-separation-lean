module

public import Sweep.WindingTag
public import Sweep.BalanceModel

/-! # A deterministic volume bound with an exponentially integrable excess -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d : ℝ}

def energy (i : Axis) (h : History L n) := ∑ A ∈ cycles h.1, (WC h.2.2 i A:ℝ)^2

def shortPart (d : ℝ) (i : Axis) (h : History L n) :=
  ∑ A ∈ cycles h.1, if d * A.card < (L:ℝ) then (WC h.2.2 i A:ℝ)^2 else 0

def cap (d : ℝ) (L : ℕ) := (d * (L:ℝ)^2)^2

def debt (v g : ℝ) (h : History L n) := 2 * Real.exp (-(L:ℝ)) * tagBill v g h

theorem debt_nn (v g : ℝ) (h : History L n) : 0 ≤ debt v g h :=
  mul_nonneg (by positivity) (bill_pos v g h)

theorem length_bound (hl : 0 < L) (hd : 0 ≤ d) {e : ℝ} (he : 0 ≤ e)
    (hh : ∀ A ∈ cycles h.1, d * A.card < (L:ℝ)*|(WC h.2.2 i A:ℝ)| →
      (WC h.2.2 i A:ℝ)^2 ≤ e) :
    energy i h ≤ cap d L + (L:ℝ)^3 * e := by
  have hl' : 0 < (L:ℝ) := by positivity
  have hn : (∑ A ∈ cycles h.1, (A.card:ℝ)) = (L:ℝ)^3 := by
    have hs := Mott.Wind.sum_cycles (N := L^3) h.1 (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,Nat.cast_pow] at hs
    exact hs
  have hc : ((cycles h.1).card:ℝ) ≤ (L:ℝ)^3 := by
    exact_mod_cast (show (cycles h.1).card ≤ L^3 from card_image_le.trans (by simp [Label]))
  have hp : (∑ A ∈ cycles h.1, (d / L * A.card)^2) ≤ cap d L := by
    refine (sum_sq_le_sq_sum_of_nonneg fun _ _ => by positivity).trans_eq ?_
    rw [← mul_sum,hn,cap]
    field_simp
  refine le_trans (b := ∑ A ∈ cycles h.1, ((d / L * A.card)^2 + e))
    (sum_le_sum fun A hA => ?_) ?_
  · by_cases hx : d * A.card < (L:ℝ)*|(WC h.2.2 i A:ℝ)|
    · exact (hh A hA hx).trans (le_add_of_nonneg_left (sq_nonneg _))
    rw [← sq_abs]
    refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (le_add_of_nonneg_right he)
    rw [div_mul_eq_mul_div, le_div_iff₀ hl',mul_comm]
    exact le_of_not_gt hx
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add hp (mul_le_mul_of_nonneg_right hc he)

theorem energy_le (hl : 0 < L) (hv : 0 < v) (hg : 0 ≤ g)
    (hh : mass v g h ≠ 0) (i : Axis) :
    energy i h ≤ cap (price v g) L + (L:ℝ)^3 * debt v g h :=
  length_bound hl (price_pos hv hg).le (debt_nn _ _ _)
    fun _ hA hA' => (excess_tag hl hv.le hg hh hA hA').2

theorem short_le (hl : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (hh : mass v g h ≠ 0) (i : Axis) :
    shortPart (price v g) i h ≤ (L:ℝ)^3 * debt v g h := by
  have hc : ((cycles h.1).card:ℝ) ≤ (L:ℝ)^3 := by
    exact_mod_cast (show (cycles h.1).card ≤ L^3 from card_image_le.trans (by simp [Label]))
  refine le_trans (sum_le_card_nsmul _ _ (debt v g h) fun A hA => ?_) ?_
  · split
    · next ht =>
      by_cases hx : WC h.2.2 i A = 0
      · simpa [hx] using debt_nn v g _
      exact (excess_tag hl hv hg hh hA
        (ht.trans_le (le_mul_of_one_le_right (by positivity) (one_turn hx)))).2
    exact debt_nn v g _
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (debt_nn _ _ _)

end Kernel
end Sweep
