module

public import Sweep.ParcelResult
public import Sweep.SampleWedge

/-! # All powers of the observed fraction, with the physical volume taken first -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Mott.Profile Mott.Marks
variable {r b C d k : ℕ} {i j : Fin r} {τ : Equiv.Perm (Fin r)} {δ : ℝ}


def moment (v g : ℝ) (r L : ℕ) := avg v g (fun σ : Perm L => (fraction (L^2) σ)^r)

theorem unit_modulus {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (r : ℕ) : |a^r-b^r| ≤ r * |a-b| := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ht := abs_add_le ((a^r-b^r)*a) (b^r*(a-b))
    rw [pow_succ,pow_succ,show a^r*a-b^r*b = (a^r-b^r)*a+b^r*(a-b) by ring,
      Nat.cast_succ,add_mul,one_mul]
    rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (pow_nonneg hb.1 r)] at ht
    exact ht.trans (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) ha.2).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hb.1 hb.2)))

theorem avg_close (hv : 0 ≤ v) (hg : 0 ≤ g) {F H U : Perm L → ℝ}
    (hh : ∀ σ, |F σ - H σ| ≤ U σ) : |avg v g F - avg v g H| ≤ avg v g U := by
  rw [← avg_sub,avg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
  rw [abs_mul,abs_of_nonneg (law_nonneg hv hg _)]
  exact mul_le_mul_of_nonneg_left (hh σ) (law_nonneg hv hg _)

theorem moment_limit (hv : 1 ≤ v) (hg : 10^19 ≤ g)
    (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g))) (r : ℕ) :
    Tendsto (moment v g r) atTop (𝓝 ((θminus v g)^r)) := by
  have hv' : 0 ≤ v := by linarith
  have hg' : 0 ≤ g := by linarith
  have hθ : θminus v g ∈ Set.Icc (0:ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun _ => tail_unit hv' hg' _ _)
  have ha : Tendsto (area_error v g (θminus v g)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using!
      mass_moment hv hg (k := fun L => L^2) (tendsto_pow_atTop (by decide)) ht 1 one_pos
  have hh := ha.const_mul (r:ℝ)
  rw [mul_zero] at hh
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hh.eventually (gt_mem_nhds he)] with L hL
  rw [Real.dist_eq]
  have hm := avg_close hv' hg' (L := L) (fun σ =>
    unit_modulus (fraction_unit (L^2) σ) hθ r)
  rw [avg_const hv' hg',avg_scale] at hm
  exact hm.trans_lt hL

def succession (v g : ℝ) (τ : Equiv.Perm (Fin r)) (L : ℕ) :=
  avg v g (fun σ : Perm L => score (L^2) τ σ)

theorem order_physical (hv : 0 ≤ v) (hg : 0 < g) (hL : 3 ≤ L)
    (h : order_estimate L C k b g⁻¹ (Mott.beta (2*v/g) g⁻¹) δ)
    (hd : 0 < d) (hl : d ≤ L) (hij : i ≠ j) (τ : Equiv.Perm (Fin r)) :
    |succession v g (τ * Equiv.swap i j) L - succession v g τ L| ≤
      moment v g 2 L - 2*P₂ v g L + exchangeCost L r d
        (contactCost b C δ δ (tail v g k L - tail v g (L^2) L)) := by
  rw [exchange_time v hg] at h
  have he := h d r hd hl i j hij τ
  simp only [thermal_avg v hg,← tail_eq v hg] at he
  have hl : P₂ v g L ≤ avg v g Mott.Tip.gramMass := avg_mono hv hg.le (distinct_gram hL)
  have hm : avg v g (second (p := L^3) (L^2)) = moment v g 2 L := by
    unfold moment second
    simp only [ticket_mass]
  rw [hm] at he
  exact he.trans (add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left hl zero_le_two) _) le_rfl)

end Sweep
