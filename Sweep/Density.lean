module

public import Sweep.Exchange
public import Sweep.Borel

/-! # Full relative length of the normal exchange set at a fixed temperature -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open MeasureTheory

variable {S B : ℝ}

theorem density_sandwich (hs : 0 < S) (hb : S ≤ B) (hv : 0 < v) (A : Set ℝ)
    (he : Set.Icc (2*v/B) (2*v/S) ⊆ A) :
    1 - S/B ≤ volume.real (A ∩ Set.Icc 0 (2*v/S)) / (2*v/S) ∧
      volume.real (A ∩ Set.Icc 0 (2*v/S)) / (2*v/S) ≤ 1 := by
  have hb' := hs.trans_le hb
  have hp : 0 < 2*v/S := by positivity
  have hq : 0 < 2*v/B := by positivity
  have hd : 2*v/B ≤ 2*v/S := by gcongr
  have ht : A ∩ Set.Icc 0 (2*v/S) ⊆ Set.Icc 0 (2*v/S) := Set.inter_subset_right
  have hu := measureReal_mono (μ := volume) ht (measure_Icc_lt_top.ne)
  rw [Real.volume_real_Icc,sub_zero,max_eq_left hp.le] at hu
  have hl : Set.Icc (2*v/B) (2*v/S) ⊆ A ∩ Set.Icc 0 (2*v/S) := fun x h =>
    ⟨he h, hq.le.trans h.1,h.2⟩
  have hf := measureReal_mono (μ := volume) hl
    ((measure_mono ht).trans_lt measure_Icc_lt_top).ne
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hd)] at hf
  refine ⟨(le_div_iff₀ hp).mpr (le_trans ?_ hf), (div_le_one hp).mpr hu⟩
  exact le_of_eq (by field_simp)

/-- The coefficient S is chosen once. Each tolerance uses a fixed finite B. -/
theorem density_one (hs : 2048 ≤ S) (h : ∀ B ≥ S, IntervalResult S B) (i : Axis) :
    Tendsto (fun v => volume.real (normal v i ∩ Set.Icc 0 (2*v/S)) / (2*v/S))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < S := by linarith
  obtain ⟨B,hB⟩ := exists_gt (max S (S/ε))
  obtain ⟨hb,hb'⟩ := max_lt_iff.mp hB
  have hu : S/B < ε := by
    rw [div_lt_iff₀ (hp.trans hb),mul_comm]
    exact (div_lt_iff₀ he).mp hb'
  obtain ⟨v₀,c,p,h₀,_,_,hv⟩ := h B hb.le
  filter_upwards [eventually_ge_atTop v₀] with v hv'
  have hpos : 0 < v := (by norm_num : (0:ℝ) < 2^45).trans_le (h₀.trans hv')
  have hn : Set.Icc (2*v/B) (2*v/S) ⊆ normal v i :=
    fun g hg => (((hv v hv').2 g hg).2.2.2.2 i).1
  obtain ⟨hl,hr⟩ := density_sandwich hp hb.le hpos _ hn
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

theorem T0a :
    ∃ S : ℝ, 2048 ≤ S ∧ (∀ B ≥ S, IntervalResult S B) ∧ ∀ i : Axis,
      (∀ v : ℝ, MeasurableSet (normal v i)) ∧
      Tendsto (fun v => volume.real (normal v i ∩ Set.Icc 0 (2*v/S)) / (2*v/S))
        atTop (𝓝 1) := by
  obtain ⟨S,hS,h⟩ := intervals
  exact ⟨S,hS,h,fun i => ⟨fun v => measurable_normal v i,density_one hS h i⟩⟩

end Sweep
