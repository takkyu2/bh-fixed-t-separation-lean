module

public import Sweep.BondJet
public import Sweep.BondWord

/-! # Taking the refinement limit at fixed volume and temperature -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Full
set_option synthInstance.maxSize 512

open scoped Matrix.Norms.Operator
open NormedSpace

variable {L K n m : ℕ} {r B t : ℝ}


open Resolvent (bondField bond_diag bondSum)
open Sweep.Current (draw oriented line)

def bondLaw (L K n m : ℕ) {w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) :=
  (fixedLaw K n m (L^3) 0 (cubic_positive (L := L) hr)
    (div_nonneg hw (by positivity : 0 ≤ ((n+1:ℕ):ℝ)))).unit

theorem law_total (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ)
    {w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) :
    ∀ᶠ n in atTop, (bondLaw L K n m hr hw).total = 1 := by
  have : NeZero L := ⟨by omega⟩
  have hz := (mesh_partition (by omega : 0 < L) (m+1) r 0 w).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hz.eventually (lt_mem_nhds (Z_pos L hr (by positivity)))] with n hn
  apply Weighted.unit_total
  rw [fixed_total hp]
  exact hn

theorem exact_square (hL : 3 ≤ L) (r B : ℝ) (i : Axis) (f : Site L → ℝ) :
    HasSum (fun n => ∑ a : History L n,
      mass r B a * line (draw (oriented i f)) a.2.2 ^ 2)
      (fullSquare (propagated (bondField i f) (L^3) 0 B (cubicRates L r)) / Z L r B) := by
  have hu := hasSum_sum (s := univ) (fun σ _ =>
    hasSum_sum (s := univ) (fun x _ => jet_mass hL r B 0 i σ f x))
  simpa only [History,Fintype.sum_prod_type,fullSquare,div_div,sum_div] using hu

def meshSignal (hp : L^3 ≤ K) (n m : ℕ) {w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) (f : Site L → ℝ) :=
  (bondLaw L K n m hr hw).eval fun z => bondSum hp z i f ^ 2

theorem signal_limit (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ) {w : ℝ}
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) (f : Site L → ℝ) :
    Tendsto (fun n => meshSignal hp n m hr hw i f) atTop
      (𝓝 (fullSquare (propagated (bondField i f) (L^3) 0 (((m+1:ℕ):ℝ)*w) (cubicRates L r)) /
        Z L r (((m+1:ℕ):ℝ)*w))) := by
  have : NeZero L := ⟨by omega⟩
  have hu := (continuous_square (p := L^3) (S := Site L)).continuousAt.tendsto.comp
    (meshed_limit (bond_diag i f) (L^3) m 0 w (cubicRates L r))
  have hz := (mesh_partition (by omega : 0 < L) (m+1) r 0 w).comp (tendsto_add_atTop_nat 1)
  have hd := hu.div hz (Z_pos L hr (by positivity)).ne'
  simp only [meshSignal,bondLaw,bondSum,Resolvent.flow,law_square hp]
  exact hd

variable {v g : ℝ}

theorem stepTime (m : ℕ) (hv : 0 < v) (hg : 0 < g) :
    0 ≤ v*g/((m+1:ℕ):ℝ) := by positivity

theorem signal_estimate (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ)
    (hv : 0 < v) (hg : 0 < g) (i : Axis) (f : Site L → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∀ᶠ n in atTop, meshSignal hp n m (inv_nonneg.mpr hg.le) (stepTime m hv hg) i f ≤
      3 * v * (L:ℝ)^3 := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨a,ha,hb⟩ := Sweep.Current.signal hv.le hg.le i f
  simp_rw [Sweep.mass_eq v hg] at ha
  have ht := signal_limit hL hp m (inv_nonneg.mpr hg.le) (stepTime m hv hg) i f
  rw [mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0),← ha.unique (exact_square hL _ _ i f)] at ht
  have he : ∑ x, f x ^ 2 ≤ (L:ℝ)^3 := by
    have h (x : Site L) : f x ^ 2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,site_card,Nat.cast_pow]
      using sum_le_sum (s := univ) fun x _ => h x
  have hh : a < 3 * v * (L:ℝ)^3 := by
    refine hb.trans_lt ((mul_le_mul_of_nonneg_left he (by positivity)).trans_lt ?_)
    gcongr
    norm_num
  exact (ht.eventually (gt_mem_nhds hh)).mono fun _ h => le_of_lt h

end Mott.Wind.Full
