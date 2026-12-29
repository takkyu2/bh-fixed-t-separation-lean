module

public import Sweep.LegWedge
public import Sweep.SampleSymmetry

/-! # Asymptotic cancellation of the signed discrepancy on the physical thermal measure -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open Mott.Profile Mott.Marks
variable {r b C d k : ℕ} {i j : Fin r} {τ : Equiv.Perm (Fin r)} {δ : ℝ}



def legMoment (v g : ℝ) (m L : ℕ) := avg v g (fun σ : Perm L => (fraction m σ)^2)

theorem legMoment_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hv : 1 ≤ v) (hg : 10^19 ≤ g)
    (ht : Tendsto (fun L => tail v g (m L) L) atTop (𝓝 (θminus v g))) :
    Tendsto (fun L => legMoment v g (m L) L) atTop (𝓝 ((θminus v g)^2)) := by
  have hv' : 0 ≤ v := by linarith
  have hg' : 0 ≤ g := by linarith
  have hθ : θminus v g ∈ Set.Icc (0:ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun _ => tail_unit hv' hg' _ _)
  have ha : Tendsto (fun L => avg v g (fun σ : Perm L => |fraction (m L) σ - θminus v g|)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using!
      mass_moment hv hg hm ht 1 one_pos
  have hh := ha.const_mul ((2:ℕ):ℝ)
  rw [mul_zero] at hh
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hh.eventually (gt_mem_nhds he)] with L hL
  rw [Real.dist_eq]
  have hm := avg_close hv' hg' (L := L) (fun σ =>
    unit_modulus (fraction_unit (m L) σ) hθ 2)
  rw [avg_const hv' hg',avg_scale] at hm
  exact hm.trans_lt hL

def observedBias (v g : ℝ) (m : ℕ) (A : Site L → Site L → ℝ) :=
  signedThermal L g⁻¹ (v*g) A m

theorem leg_physical {m : ℕ} {A : Site L → Site L → ℝ}
    (hv : 0 ≤ v) (hg : 0 < g) (hL : 3 ≤ L)
    (h : leg_estimate L C k b g⁻¹ (Mott.beta (2*v/g) g⁻¹) δ)
    (hd : 0 < d) (hl : d ≤ L) (hm : m ≤ L^2) (ha : ∀ z w, |A z w| ≤ 1) :
    |observedBias v g m A| ≤
      legMoment v g m L - 2*P₂ v g L + exchangeCost L 2 d
        (contactCost b C δ δ (tail v g k L - tail v g (L^2) L)) := by
  rw [exchange_time v hg] at h
  have he := h d m hd hl hm A ha
  simp only [thermal_avg v hg,← tail_eq v hg] at he
  have hl : P₂ v g L ≤ avg v g Mott.Tip.gramMass := avg_mono hv hg.le (distinct_gram hL)
  have hm : avg v g (second (p := L^3) m) = legMoment v g m L := by
    unfold legMoment second
    simp only [ticket_mass]
  rw [hm] at he
  exact he.trans (add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left hl zero_le_two) _) le_rfl)

theorem leg_limit {m : ℕ → ℕ} (hv : 1 ≤ v) (hg : 10^19 ≤ g)
    (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g)))
    (he : Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)))
    (h : ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, 0 < C → ∀ k : ℕ,
      ∀ᶠ L : ℕ in atTop, leg_estimate L C k b g⁻¹ (Mott.beta (2*v/g) g⁻¹) δ)
    (hm : Tendsto m atTop atTop) (hk : ∀ L : ℕ, m L ≤ L^2)
    (htm : Tendsto (fun L => tail v g (m L) L) atTop (𝓝 (θminus v g)))
    (A : ∀ L, Site L → Site L → ℝ) (ha : ∀ L z w, |A L z w| ≤ 1) :
    Tendsto (fun L => observedBias v g (m L) (A L)) atTop (𝓝 0) := by
  have h₀ := (legMoment_limit hm hv hg htm).sub (he.const_mul 2)
  rw [show (θminus v g)^2 - 2*((θminus v g)^2/2) = 0 by ring] at h₀
  obtain ⟨⟨f,hf,hw⟩,_⟩ := ordinary_limits hv hg
  have hu := hw.sub_const (θminus v g)
  rw [sub_self] at hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,C,hC,δ,hδ,k,hk'⟩ := choose_charge b 2 hε hu
  have hh := h₀.add (volume_charge 2 d b C δ ((hf k).sub ht))
  rw [zero_add] at hh
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop d,h δ hδ C hC k,
    hh.eventually (gt_mem_nhds hk')] with L hL hl ho hx
  rw [Real.dist_eq,sub_zero]
  exact (leg_physical (by linarith) (by linarith) hL ho hd hl (hk L) (ha L)).trans_lt hx

end Sweep
