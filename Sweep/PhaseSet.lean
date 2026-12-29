module

public import Sweep.Density

/-! # Ordinary phase limits as a Borel condition on the coupling -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

/-- Fixed parameters where ordinary cycle and winding limits coexist.
The cutoff k is sent to infinity only after the thermodynamic limit. -/
def exchangePhase (v c : ℝ) : Set ℝ :=
  {g | 0 < g ∧ ∃ θ κ : ℝ, 31/32 ≤ θ ∧ θ < 1 ∧ 0 < κ ∧ c*(2*v/g) ≤ κ ∧
    (∃ f : ℕ → ℝ, (∀ k, Tendsto (tail v g k) atTop (𝓝 (f k))) ∧ Tendsto f atTop (𝓝 θ)) ∧
    Tendsto (P₂ v g) atTop (𝓝 (θ^2/2)) ∧
    ∀ i : Axis, Tendsto (Y v g i) atTop (𝓝 0) ∧
      Tendsto (fun L : ℕ => I v g i L / L) atTop (𝓝 κ) ∧
      Tendsto (fun L : ℕ => J v g i L / L) atTop (𝓝 (-κ)) ∧
      Tendsto (fun L : ℕ => (I v g i L - J v g i L) / (v*L)) atTop (𝓝 (2*κ/v))}

open MeasureTheory

namespace Phase

def massAt (v : ℝ) (k : ℕ) (g : ℝ) := limsup (tail v g k) atTop
def massLimit (v g : ℝ) := limsup (fun k => massAt v k g) atTop
def coefficient (v g : ℝ) := limsup (fun L : ℕ => I v g 0 L / L) atTop

theorem measurable_massAt (v : ℝ) (k : ℕ) : Measurable (massAt v k) :=
  Measurable.limsup fun _ => Finset.measurable_fun_sum _ fun σ _ =>
    (measurable_law v σ).mul measurable_const

theorem measurable_massLimit (v : ℝ) : Measurable (massLimit v) :=
  Measurable.limsup (measurable_massAt v)

theorem measurable_I (v : ℝ) (i : Axis) (L : ℕ) : Measurable fun g => I v g i L :=
  Measurable.tsum fun _ => Finset.measurable_fun_sum _ fun h _ =>
    (measurable_mass v h).mul measurable_const

theorem measurable_J (v : ℝ) (i : Axis) (L : ℕ) : Measurable fun g => J v g i L :=
  Measurable.tsum fun _ => Finset.measurable_fun_sum _ fun h _ =>
    (measurable_mass v h).mul measurable_const

theorem measurable_coefficient (v : ℝ) : Measurable (coefficient v) :=
  Measurable.limsup fun L => (measurable_I v 0 L).div measurable_const

theorem limits {f : ℕ → ℝ → ℝ} {a : ℝ → ℝ}
    (h : ∀ n, Measurable (f n)) (ha : Measurable a) :
    MeasurableSet {x | Tendsto (fun n => f n x) atTop (𝓝 (a x))} := by
  have hh : MeasurableSet {x | Tendsto (fun n => f n x - a x) atTop (𝓝 0)} :=
    measurableSet_tendsto _ fun n => (h n).sub ha
  simpa only [tendsto_sub_nhds_zero_iff] using hh

theorem all {ι : Type} [Countable ι] {p : ℝ → ι → Prop}
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem test (v g c : ℝ) : g ∈ exchangePhase v c ↔
    0 < g ∧ 31/32 ≤ massLimit v g ∧ massLimit v g < 1 ∧
    0 < coefficient v g ∧ c*(2*v/g) ≤ coefficient v g ∧
    (∀ k, Tendsto (tail v g k) atTop (𝓝 (massAt v k g))) ∧
    Tendsto (fun k => massAt v k g) atTop (𝓝 (massLimit v g)) ∧
    Tendsto (P₂ v g) atTop (𝓝 ((massLimit v g)^2/2)) ∧
    ∀ i : Axis, Tendsto (Y v g i) atTop (𝓝 0) ∧
      Tendsto (fun L : ℕ => I v g i L / L) atTop (𝓝 (coefficient v g)) ∧
      Tendsto (fun L : ℕ => J v g i L / L) atTop (𝓝 (-coefficient v g)) ∧
      Tendsto (fun L : ℕ => (I v g i L - J v g i L) / (v*L)) atTop
        (𝓝 (2*coefficient v g/v)) := by
  constructor
  · rintro ⟨hg,θ,κ,ht,hu,hk,hc,⟨f,hf,hm⟩,hp,h⟩
    have eq : (fun k => massAt v k g) = f := funext fun k => (hf k).limsup_eq
    have eq' : massLimit v g = θ := by rw [massLimit,eq,hm.limsup_eq]
    have eq'' : coefficient v g = κ := (h 0).2.1.limsup_eq
    subst f
    rw [eq',eq'']
    exact ⟨hg,ht,hu,hk,hc,hf,hm,hp,h⟩
  · rintro ⟨hg,ht,hu,hk,hc,hf,hm,hp,h⟩
    exact ⟨hg,_,_,ht,hu,hk,hc,⟨_,hf,hm⟩,hp,h⟩

theorem both {p q : ℝ → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} := hp.inter hq

theorem measurable_phase (v c : ℝ) : MeasurableSet (exchangePhase v c) := by
  change MeasurableSet {g | g ∈ exchangePhase v c}
  simp_rw [test]
  have ht := measurable_massLimit v
  have hk := measurable_coefficient v
  refine both (measurableSet_lt measurable_const measurable_id)
    (both (measurableSet_le measurable_const ht)
    (both (measurableSet_lt ht measurable_const)
    (both (measurableSet_lt measurable_const hk)
    (both (measurableSet_le (measurable_const.mul (measurable_const.div measurable_id)) hk)
    (both ?_ (both ?_ (both ?_ ?_)))))))
  · refine all fun k => limits (f:=fun L g => tail v g k L) ?_ (measurable_massAt v k)
    exact fun _ => Finset.measurable_fun_sum _ fun σ _ => (measurable_law v σ).mul measurable_const
  · exact limits (measurable_massAt v) ht
  · exact limits (fun L => measurable_pair L v) ((ht.pow_const 2).div measurable_const)
  · refine all fun i => both ?_ (both ?_ (both ?_ ?_))
    · exact limits (fun L => measurable_Y L v i) measurable_const
    · exact limits (fun L => (measurable_I v i L).div measurable_const) hk
    · exact limits (fun L => (measurable_J v i L).div measurable_const) hk.neg
    · exact limits (fun L => ((measurable_I v i L).sub (measurable_J v i L)).div measurable_const)
        ((measurable_const.mul hk).div measurable_const)

end Phase

end Sweep
