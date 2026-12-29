module

public import Sweep.Density
public import Sweep.Right
public import Sweep.Weak

/-! # Strict separation of the positive sets without an interval assumption -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


variable {S : ℝ}

theorem weak_limit (hv : 2^45 ≤ v) (hg : g ∈ Set.Icc (1/2^27) (1/2^26)) (i : Axis) :
    161/100 ≤ liminf (Y v g i) atTop ∧ g ∈ sf v i := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (Y v g i) :=
    ⟨2,(eventually_ge_atTop 3).mono fun _ hl => (weak_window hv hg i hl).2⟩
  have hl : ∀ᶠ L : ℕ in atTop, 161/100 ≤ Y v g i L :=
    (eventually_ge_atTop 3).mono fun _ hL => (weak_window hv hg i hL).1
  have he := le_liminf_of_le hu.isCoboundedUnder_ge hl
  exact ⟨he, (by norm_num : (0:ℝ) ≤ 1/2^27).trans hg.1,
    (by norm_num : (0:ℝ) < 161/100).trans_le
      (he.trans (liminf_le_limsup hu ⟨_,hl⟩))⟩

theorem sf_upper (hv : 2^45 ≤ v) (i : Axis) : G ∈ upperBounds (sf v i) := by
  intro g hg
  by_contra! h
  exact (ne_of_gt hg.2) (charge_vanish ((by norm_num : (512:ℝ) ≤ 2^45).trans hv) h.le i)

theorem sf_range (hv : 2^45 ≤ v) (i : Axis) :
    1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ G := by
  have he := (weak_limit hv (show (1:ℝ)/2^26 ∈ Set.Icc (1/2^27) (1/2^26) by
    constructor <;> norm_num) i).2
  exact ⟨le_csSup ⟨G,sf_upper hv i⟩ he, csSup_le ⟨_,he⟩ (sf_upper hv i)⟩

theorem macro_subset (hv : 0 ≤ v) : macroscopic v ⊆ infiniteCycles v := by
  rintro g ⟨hg,h⟩
  exact ⟨hg,h.trans_le ((pair_le_θ hv hg).trans (θ_order hv hg))⟩

theorem bounds_of_normal (hv : 2^45 ≤ v) (i : Axis) (h : g ∈ normal v i) :
    g ≤ sSup (macroscopic v) ∧ sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
      sSup (infiniteCycles v) ≤ D*v := by
  have hn : g ∈ macroscopic v := ⟨h.1.le,h.2.2⟩
  have he := (by norm_num : (512:ℝ) ≤ 2^45).trans hv
  have hsub := macro_subset (show 0 ≤ v by linarith)
  have hu : BddAbove (infiniteCycles v) := ⟨D*v,far_upper he⟩
  exact ⟨le_csSup (hu.mono hsub) hn,csSup_le_csSup hu ⟨_,hn⟩ hsub,
    csSup_le ⟨_,hsub hn⟩ (far_upper he)⟩

theorem strict_endpoints (h : IntervalResult S S) :
    ∃ v₀ : ℝ, 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ i : Axis,
      1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ G ∧ G < 2*v/S ∧
      2*v/S ∈ normal v i ∧
      2*v/S ≤ sSup (macroscopic v) ∧
      sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
      sSup (infiniteCycles v) ≤ D*v := by
  obtain ⟨v₀,c,p,h₀,_,_,he⟩ := h
  refine ⟨v₀,h₀,fun v hv i => ?_⟩
  obtain ⟨hl,hu⟩ := sf_range (h₀.trans hv) i
  obtain ⟨hg,hh⟩ := he v hv
  have hn := ((hh _ ⟨le_rfl,le_rfl⟩).2.2.2.2 i).1
  exact ⟨hl,hu,lt_of_lt_of_le (by linarith [G_pos]) hg,hn,
    bounds_of_normal (h₀.trans hv) i hn⟩

theorem T0 :
    ∃ S v₀ : ℝ, 2048 ≤ S ∧ 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ i : Axis,
      1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ G ∧ G < 2*v/S ∧
      2*v/S ∈ normal v i ∧
      2*v/S ≤ sSup (macroscopic v) ∧
      sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
      sSup (infiniteCycles v) ≤ D*v := by
  obtain ⟨S,hs,h⟩ := intervals
  obtain ⟨v₀,hv,h'⟩ := strict_endpoints (h S le_rfl)
  exact ⟨S,v₀,hs,hv,h'⟩

theorem physical_separation :
    ∃ v₀ : ℝ, 2^45 ≤ v₀ ∧ ∀ t : ℝ, 0 < t → ∀ v ≥ v₀, ∀ i : Axis,
      t * sSup (sf v i) < t * sSup (macroscopic v) ∧
      t * sSup (macroscopic v) ≤ t * sSup (infiniteCycles v) := by
  obtain ⟨S,v₀,_,hv,h⟩ := T0
  refine ⟨v₀,hv,fun t ht v he i => ?_⟩
  obtain ⟨_,h₁,h₂,_,h₃,h₄,_⟩ := h v he i
  exact ⟨mul_lt_mul_of_pos_left ((h₁.trans_lt h₂).trans_le h₃) ht,
    mul_le_mul_of_nonneg_left h₄ ht.le⟩

theorem diverging_ratio (i : Axis) :
    Tendsto (fun v => sSup (macroscopic v) / sSup (sf v i)) atTop atTop := by
  obtain ⟨S,v₀,hs,_,h⟩ := T0
  have hS : 0 < S := by linarith
  have he : Tendsto (fun v : ℝ => (2*v/S)/G) atTop atTop :=
    ((tendsto_id.const_mul_atTop zero_lt_two).atTop_div_const hS).atTop_div_const G_pos
  refine tendsto_atTop_mono' atTop ?_ he
  filter_upwards [eventually_ge_atTop v₀,eventually_ge_atTop 0] with v hv hp
  obtain ⟨h₀,h₁,_,_,h₂,_⟩ := h v hv i
  have ha : 0 < sSup (sf v i) := (by norm_num : (0:ℝ) < 1/2^26).trans_le h₀
  have hu : 0 ≤ sSup (macroscopic v) := le_trans (by positivity) h₂
  gcongr

end Sweep
