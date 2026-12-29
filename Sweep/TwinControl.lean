module

public import Sweep.TwinRead
public import Sweep.GreenTail

/-! # Fourth-moment estimates uniform in the spatial profiles after refinement -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Twin
set_option synthInstance.maxSize 512


variable {L K n m : ℕ} {v g C : ℝ}
open Resolvent Full Sweep.Current


def costV (v C : ℝ) := (2*v)^2 * pricePow C 2 + 1

theorem costV_pos (v C : ℝ) : 0 < costV v C := by unfold costV pricePow; positivity

def fourth (hp : L^3 ≤ K) (n m : ℕ) {r w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) (f : Site L → ℝ) :=
  (bondLaw L K n m hr hw).eval fun z => (bondSum hp z i f ^ 2)^2

theorem eventual_fourth (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ)
    (hv : 1 ≤ v) (hg : 0 < g) (hc : 0 ≤ C)
    (h : ∀ a : Site L, Tags.growth (labelledThermal L g⁻¹ (v*g)) a ≤ C)
    (i : Axis) (f : Site L → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∀ᶠ n in atTop, fourth hp n m (inv_nonneg.mpr hg.le)
      (stepTime m (lt_of_lt_of_le zero_lt_one hv) hg) i f ≤ costV v C * ((L:ℝ)^3)^2 := by
  have : NeZero L := ⟨by omega⟩
  have hv' := lt_of_lt_of_le zero_lt_one hv
  have he : 2*v*(∑ x, f x ^ 2) ≤ 2*v*(L:ℝ)^3 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h (x : Site L) : f x ^ 2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,site_card,Nat.cast_pow]
      using sum_le_sum (s := univ) fun x _ => h x
  obtain ⟨a,ha,hb⟩ := scalar_moment hv hg hc h i f he (by positivity) 2
  simp_rw [Sweep.mass_eq v hg] at ha
  have ht := refinement hL true _ (bond_diag i f) hp m (inv_nonneg.mpr hg.le) (stepTime m hv' hg)
  rw [mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0),
    ← ha.unique (total_square hL _ _ i f)] at ht
  have hh : a < costV v C * ((L:ℝ)^3)^2 := by
    apply hb.trans_lt
    rw [costV,add_mul,mul_pow]
    linarith [show 0 < ((L:ℝ)^3)^2 from by positivity]
  filter_upwards [ht.eventually (gt_mem_nhds hh)] with n hn
  rw [reading_total] at hn
  exact le_of_lt hn

theorem scan_square [NeZero L] (F : Axis → Site L → Bool → ℝ) :
    (scan 0 F)^2 ≤ 48018 * scan 0 (fun i k e => (F i k e)^2) := by
  let a := scan 0 F / 48018
  have h : scan 0 (fun i k e => (2*a)*F i k e) ≤
      scan 0 (fun i k e => (F i k e)^2 + a^2) :=
    scan_mono fun i k e => by nlinarith [sq_nonneg (F i k e - a)]
  rw [scan_mul,scan_add] at h
  have hu := h.trans (add_le_add le_rfl (scan_const L 0 (sq_nonneg a)))
  unfold a at hu
  linarith

theorem eventual_bond [NeZero L] (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ)
    (hv : 1 ≤ v) (hg : 0 < g) (hc : 0 ≤ C)
    (h : ∀ a : Site L, Tags.growth (labelledThermal L g⁻¹ (v*g)) a ≤ C) :
    ∀ᶠ n in atTop, (bondLaw L K n m (inv_nonneg.mpr hg.le)
      (stepTime m (lt_of_lt_of_le zero_lt_one hv) hg)).eval (fun z => bondMass hp z ^ 2) ≤
        48018 ^ 2 * (costV v C * ((L:ℝ)^3)^2) := by
  have hf (k : Site L) (e : Bool) (x : Site L) : |modeTest k e x| ≤ 1 := by
    rw [← norm_wave x k]
    cases e
    · exact Complex.abs_im_le_norm _
    exact Complex.abs_re_le_norm _
  have hv' := lt_of_lt_of_le zero_lt_one hv
  have hh : ∀ᶠ n in atTop, ∀ i k e,
      fourth hp n m (inv_nonneg.mpr hg.le) (stepTime m hv' hg) i (modeTest k e) ≤
        costV v C * ((L:ℝ)^3)^2 :=
    eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun e =>
      eventual_fourth hL hp m hv hg hc h i _ (hf k e)
  filter_upwards [hh] with n hn
  unfold bondMass
  refine le_trans (Weighted.eval_mono _ fun _ _ => scan_square _) ?_
  rw [Weighted.eval_mul,scan_eval,sq (48018:ℝ),mul_assoc]
  have := costV_pos v C
  exact mul_le_mul_of_nonneg_left ((scan_mono (H := fun _ _ _ => costV v C * ((L:ℝ)^3)^2) hn).trans
    (scan_const L 0 (by positivity))) (by norm_num)

end Mott.Wind.Twin
