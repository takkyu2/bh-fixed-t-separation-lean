module

public import Sweep.SharpRight
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Nonanalyticity at the upper endpoints of the positive sets -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem not_analytic_edge (F : ℝ → ℝ) {s : Set ℝ} (hs : s = {x | 0 ≤ x ∧ 0 < F x})
    (h : s.Nonempty) (hb : BddAbove s) (hp : 0 < sSup s) (hn : ∀ x > 0, 0 ≤ F x) :
    ¬ AnalyticAt ℝ F (sSup s) := by
  intro hf
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hz|hz
  · obtain ⟨ε,he,ht⟩ := Metric.eventually_nhds_iff.mp hz
    obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup h (sub_lt_self _ he)
    have hu := le_csSup hb hx
    have hw := ht (y := x) (by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu)]; linarith)
    rw [hs] at hx
    exact (ne_of_gt hx.2) hw
  have hlt : ∀ᶠ x in 𝓝[>] (sSup s), sSup s < x := self_mem_nhdsWithin
  have he : 𝓝[>] (sSup s) ≤ 𝓝[≠] (sSup s) :=
    nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
  obtain ⟨x,hx,hne⟩ := (hlt.and (hz.filter_mono he)).exists
  have hx' : x ∈ s := by
    rw [hs]
    exact ⟨(hp.trans hx).le,lt_of_le_of_ne (hn _ (hp.trans hx)) (Ne.symm hne)⟩
  exact hx.not_ge (le_csSup hb hx')

theorem stiffness_pos_bound (hv : 0 < v) (hg : 0 < g) (i : Axis) :
    0 ≤ Yplus v g i := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (Y v g i) :=
    ⟨2,(eventually_ge_atTop 3).mono fun _ hl => upper hv hg i hl⟩
  have hl : ∀ᶠ L in atTop, 0 ≤ Y v g i L := by
    refine Eventually.of_forall fun L => ?_
    rw [Y,total]
    exact div_nonneg (tsum_nonneg fun n => sum_nonneg fun h _ =>
      mul_nonneg (mass_nonneg hv.le hg.le h) (sq_nonneg _)) (by positivity)
  exact (le_liminf_of_le hu.isCoboundedUnder_ge hl).trans (liminf_le_limsup hu ⟨_,hl⟩)

theorem pair_pos_bound (hv : 0 ≤ v) (hg : 0 ≤ g) : 0 ≤ Pminus v g :=
  le_liminf_of_le (pair_upper hv hg).isCoboundedUnder_ge
    ((eventually_ge_atTop 3).mono fun _ hl => (pair_unit hv hg hl).1)

theorem separated_singularities :
    ∃ v₀ : ℝ, 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ i : Axis,
      sSup (sf v i) < sSup (macroscopic v) ∧
      sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
      ¬ AnalyticAt ℝ (fun g => Yplus v g i) (sSup (sf v i)) ∧
      ¬ AnalyticAt ℝ (Pminus v) (sSup (macroscopic v)) ∧
      ¬ AnalyticAt ℝ (θplus v) (sSup (infiniteCycles v)) := by
  obtain ⟨S,v₀,_,h₀,h⟩ := sharp_T0
  refine ⟨v₀,h₀,fun v hv i => ?_⟩
  obtain ⟨ha,hb,hc,hn,hd,he,_⟩ := h v hv i
  have ht := h₀.trans hv
  have hv' : 0 < v := by linarith only [ht]
  have hm : 2*v/S ∈ macroscopic v := ⟨hn.1.le,hn.2.2⟩
  have hu : BddAbove (infiniteCycles v) := ⟨_,far_upper (by linarith : 512 ≤ v)⟩
  have hs := (weak_limit ht (show (1:ℝ)/2^26 ∈ Set.Icc (1/2^27) (1/2^26) by
    constructor <;> norm_num) i).2
  exact ⟨hb.trans_lt (hc.trans_le hd),he,
    not_analytic_edge _ rfl ⟨_,hs⟩ ⟨_,sf_upper ht i⟩ (by linarith only [ha])
      (fun _ hg => stiffness_pos_bound hv' hg i),
    not_analytic_edge _ rfl ⟨_,hm⟩ (hu.mono (macro_subset hv'.le)) (hn.1.trans_le hd)
      (fun _ hg => pair_pos_bound hv'.le hg.le),
    not_analytic_edge _ rfl ⟨_,macro_subset hv'.le hm⟩ hu (hn.1.trans_le (hd.trans he))
      (fun _ hg => (pair_pos_bound hv'.le hg.le).trans
        ((pair_le_θ hv'.le hg.le).trans (θ_order hv'.le hg.le)))⟩

end Sweep
