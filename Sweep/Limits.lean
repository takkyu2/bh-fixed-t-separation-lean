module

public import Sweep.Law

/-! # The two limits defining infinite-cycle mass, in thermodynamic order -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem small_volume_term (x : ℝ) :
    Tendsto (fun L : ℕ => x / ((L^3:ℕ):ℝ)) atTop (𝓝 0) := by
  simp only [Nat.cast_pow]
  exact tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)

variable (hv : 0 ≤ v) (hg : 0 ≤ g)
include hv hg

theorem tail_upper (k : ℕ) : IsBoundedUnder (· ≤ ·) atTop (tail v g k) :=
  ⟨1, eventually_map.mpr <| Eventually.of_forall fun L => (tail_unit hv hg k L).2⟩
theorem tail_lower (k : ℕ) : IsBoundedUnder (· ≥ ·) atTop (tail v g k) :=
  ⟨0, eventually_map.mpr <| Eventually.of_forall fun L => (tail_unit hv hg k L).1⟩
theorem pair_upper : IsBoundedUnder (· ≤ ·) atTop (P₂ v g) :=
  ⟨1, (eventually_ge_atTop 3).mono fun _ hl => (pair_unit hv hg hl).2⟩
theorem pair_lower : IsBoundedUnder (· ≥ ·) atTop (P₂ v g) :=
  ⟨0, (eventually_ge_atTop 3).mono fun _ hl => (pair_unit hv hg hl).1⟩

theorem tail_limit_nonneg (k : ℕ) : 0 ≤ liminf (tail v g k) atTop :=
  le_liminf_of_le (tail_upper hv hg k).isCoboundedUnder_ge
    (Eventually.of_forall fun L => (tail_unit hv hg k L).1)

theorem tail_order (k : ℕ) : liminf (tail v g k) atTop ≤ limsup (tail v g k) atTop :=
  liminf_le_limsup (tail_upper hv hg k) (tail_lower hv hg k)

theorem θminus_limit :
    Tendsto (fun k => liminf (tail v g k) atTop) atTop (𝓝 (θminus v g)) := by
  apply tendsto_atTop_ciInf
  · exact fun j k h => liminf_le_liminf (Eventually.of_forall fun L => tail_anti hv hg L h)
      (tail_lower hv hg _) (tail_upper hv hg _).isCoboundedUnder_ge
  · exact ⟨0, Set.forall_mem_range.mpr (tail_limit_nonneg hv hg)⟩

theorem θplus_limit :
    Tendsto (fun k => limsup (tail v g k) atTop) atTop (𝓝 (θplus v g)) := by
  apply tendsto_atTop_ciInf
  · exact fun j k h => limsup_le_limsup (Eventually.of_forall fun L => tail_anti hv hg L h)
      (tail_lower hv hg _).isCoboundedUnder_le (tail_upper hv hg _)
  · exact ⟨0, Set.forall_mem_range.mpr fun k =>
      (tail_limit_nonneg hv hg k).trans (tail_order hv hg k)⟩

theorem θ_order : θminus v g ≤ θplus v g :=
  le_of_tendsto_of_tendsto (θminus_limit hv hg) (θplus_limit hv hg)
    (Eventually.of_forall (tail_order hv hg))

theorem pair_le_θ : Pminus v g ≤ θminus v g := by
  refine le_ciInf fun k => le_of_forall_lt fun y hy => ?_
  obtain ⟨b,hyb,hb⟩ := exists_between hy
  obtain ⟨a,hba,ha⟩ := exists_between hb
  refine hyb.trans_le (le_liminf_of_le (tail_upper hv hg _).isCoboundedUnder_ge ?_)
  filter_upwards [eventually_ge_atTop 3, eventually_lt_of_lt_liminf ha (pair_lower hv hg),
    (small_volume_term k).eventually (gt_mem_nhds (sub_pos.mpr hba))] with L hL h hs
  linarith only [h,hs,pair_tail hv hg hL k]

theorem upper_pair_le_θ : limsup (P₂ v g) atTop ≤ θplus v g := by
  refine le_ciInf fun k => le_of_forall_gt fun y hy => ?_
  obtain ⟨b,hb,hby⟩ := exists_between hy
  obtain ⟨a,ha,hab⟩ := exists_between hb
  refine lt_of_le_of_lt (limsup_le_of_le (pair_lower hv hg).isCoboundedUnder_le ?_) hby
  filter_upwards [eventually_ge_atTop 3, eventually_lt_of_limsup_lt ha (tail_upper hv hg k),
    (small_volume_term k).eventually (gt_mem_nhds (sub_pos.mpr hab))] with L hL h hs
  linarith only [h,hs,pair_tail hv hg hL k]

theorem pair_lower_of_eventual {p : ℝ}
    (h : ∀ᶠ L : ℕ in atTop, p ≤ P₂ v g L + 1 / ((L^3:ℕ):ℝ)) : p ≤ Pminus v g := by
  apply le_of_forall_lt
  intro y hy
  obtain ⟨b,hyb,hb⟩ := exists_between hy
  refine hyb.trans_le (le_liminf_of_le (pair_upper hv hg).isCoboundedUnder_ge ?_)
  filter_upwards [h,(small_volume_term 1).eventually (gt_mem_nhds (sub_pos.mpr hb))] with L hL hs
  linarith only [hL,hs]

theorem area_to_θ {p : ℝ}
    (h : ∀ᶠ L : ℕ in atTop, p ≤ tail v g (L^2) L) : p ≤ θminus v g := by
  refine le_ciInf fun k => le_liminf_of_le (tail_upper hv hg k).isCoboundedUnder_ge ?_
  filter_upwards [h,eventually_ge_atTop k] with L hL hk
  exact hL.trans (tail_anti hv hg L (hk.trans (Nat.le_self_pow (by decide) _)))

theorem zero_from_θ (h : θplus v g = 0) : Tendsto (P₂ v g) atTop (𝓝 0) := by
  have hu := upper_pair_le_θ hv hg
  rw [h] at hu
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (eventually_ge_atTop 3).mono fun _ hl => ha.trans_le (pair_unit hv hg hl).1
  · exact fun b hb => eventually_lt_of_limsup_lt (hu.trans_lt hb) (pair_upper hv hg)

end Sweep
