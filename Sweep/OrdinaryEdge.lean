module

public import Sweep.OrdinaryMass
public import Sweep.Simultaneous
public import Sweep.IdealEndpoint

/-! # Edges defined using only positive ordinary thermodynamic limits -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


/-- Restrict a positive set to points possessing an ordinary limit. -/
def positiveLimit (F : ℝ → ℕ → ℝ) :=
  {g : ℝ | 0 ≤ g ∧ ∃ a : ℝ, 0 < a ∧ Tendsto (F g) atTop (𝓝 a)}

def ordinaryCycles (v : ℝ) :=
  {g : ℝ | 0 ≤ g ∧ ∃ a : ℝ, 0 < a ∧ ∃ f : ℕ → ℝ,
    (∀ k, Tendsto (tail v g k) atTop (𝓝 (f k))) ∧ Tendsto f atTop (𝓝 a)}

theorem pos_sf (v : ℝ) (i : Axis) : positiveLimit (fun g => Y v g i) ⊆ sf v i := by
  rintro g ⟨hg,a,ha,ht⟩
  exact ⟨hg,by rw [Yplus,ht.limsup_eq]; exact ha⟩

theorem pos_macroscopic (v : ℝ) : positiveLimit (P₂ v) ⊆ macroscopic v := by
  rintro g ⟨hg,a,ha,ht⟩
  exact ⟨hg,by rw [Pminus,ht.liminf_eq]; exact ha⟩

theorem ordinary_subset (hv : 0 ≤ v) : ordinaryCycles v ⊆ infiniteCycles v := by
  rintro g ⟨hg,a,ha,f,hf,ht⟩
  have hu : (fun k => limsup (tail v g k) atTop) = f := funext fun k => (hf k).limsup_eq
  have he := θplus_limit hv hg
  rw [hu] at he
  exact ⟨hg,(tendsto_nhds_unique ht he) ▸ ha⟩

theorem ordinary_above (hv : 1 ≤ v) (hg : 10^19 ≤ g) (hc : g ∈ infiniteCycles v) :
    g ∈ ordinaryCycles v := by
  obtain ⟨hh,he⟩ := ordinary_limits hv hg
  exact ⟨hc.1,_,he.symm ▸ hc.2,hh⟩

theorem ordinary_edge (hv : 2^45 ≤ v) (hg : 10^19 ≤ g)
    (hc : g ∈ positiveLimit (P₂ v)) :
    0 ≤ sSup (positiveLimit (P₂ v)) ∧ g ≤ sSup (positiveLimit (P₂ v)) ∧
      sSup (positiveLimit (P₂ v)) ≤ sSup (macroscopic v) ∧
      sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
      sSup (ordinaryCycles v) = sSup (infiniteCycles v) := by
  have h₀ : 0 ≤ v := by linarith
  have h₁ : 1 ≤ v := by linarith
  have hi : BddAbove (infiniteCycles v) := ⟨_,far_upper (by linarith : 512 ≤ v)⟩
  have hm := hi.mono (macro_subset h₀)
  have hp := hm.mono (pos_macroscopic v)
  have ho := hi.mono (ordinary_subset h₀)
  have hx := pos_macroscopic v hc
  have hy := ordinary_above h₁ hg (macro_subset h₀ hx)
  have hz := le_csSup hp hc
  refine ⟨hc.1.trans hz,hz,csSup_le_csSup hm ⟨_,hc⟩ (pos_macroscopic v),
    csSup_le_csSup hi ⟨_,hx⟩ (macro_subset h₀),le_antisymm
      (csSup_le_csSup hi ⟨_,hy⟩ (ordinary_subset h₀)) ?_⟩
  refine csSup_le ⟨_,macro_subset h₀ hx⟩ fun t ht => ?_
  rcases le_total t g with h|h
  · exact h.trans (le_csSup ho hy)
  exact le_csSup ho (ordinary_above h₁ (hg.trans h) ht)

theorem ordinary_sf (hv : 2^45 ≤ v) (i : Axis) :
    0 ≤ sSup (positiveLimit (fun g => Y v g i)) ∧
      sSup (positiveLimit (fun g => Y v g i)) ≤ sSup (sf v i) := by
  have hx : 0 ∈ positiveLimit (fun g => Y v g i) :=
    ⟨le_rfl,2 * idealMass v,by linarith only [Bose.ideal_bound hv],Bose.ideal_response hv i⟩
  have hb : BddAbove (sf v i) := ⟨_,sf_upper hv i⟩
  exact ⟨le_csSup (hb.mono (pos_sf v i)) hx,csSup_le_csSup hb ⟨_,hx⟩ (pos_sf v i)⟩

theorem sliding_weak (hv : 2^45 ≤ v) (hg : g ∈ Set.Icc (2^18/v) (1/2^26)) (i : Axis) :
    161/100 ≤ liminf (Y v g i) atTop := by
  have hp : 0 < v := by linarith
  have hq : 0 < g := lt_of_lt_of_le (by positivity) hg.1
  have ht : v⁻¹ ≤ g/2^18 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2^18),mul_comm,← div_eq_mul_inv]
    exact hg.1
  have hb : IsBoundedUnder (· ≤ ·) atTop (Y v g i) :=
    ⟨2,(eventually_ge_atTop 3).mono fun _ hl => upper hp hq i hl⟩
  exact le_liminf_of_le hb.isCoboundedUnder_ge
    ((eventually_ge_atTop 3).mono fun _ hl => weak_lower hp hq hg.2 ht i hl)

end Sweep
