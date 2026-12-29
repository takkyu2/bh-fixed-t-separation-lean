module

public import Sweep.PhaseSet

/-! # Quantitative density for the ordinary phase and the positive lower pair criterion -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open MeasureTheory

theorem phase_normal (v c : ℝ) (i : Axis) : exchangePhase v c ⊆ normal v i := by
  rintro g ⟨hg,θ,κ,ht,_,_,_,_,hp,h⟩
  refine ⟨hg,(h i).1.limsup_eq,?_⟩
  rw [Pminus,hp.liminf_eq]
  exact div_pos (pow_pos (by linarith only [ht]) _) (by norm_num)

namespace Phase

variable {G S v₀ : ℝ}

theorem sandwich (hs : 0 < S) (hG : 0 < G) (hv : 0 < v) (he : G ≤ 2*v/S)
    (A : Set ℝ) (ha : Set.Icc G (2*v/S) ⊆ A) :
    1 - G/(2*v/S) ≤ volume.real (A ∩ Set.Icc 0 (2*v/S)) / (2*v/S) ∧
      volume.real (A ∩ Set.Icc 0 (2*v/S)) / (2*v/S) ≤ 1 := by
  have hg : S ≤ 2*v/G := (le_div_iff₀ hG).mpr (by rw [mul_comm]; exact (le_div_iff₀ hs).mp he)
  have e : 2*v/(2*v/G) = G := by field_simp
  have e' : S/(2*v/G) = G/(2*v/S) := by field_simp
  rw [← e']
  exact density_sandwich hs hg hv A (by rw [e]; exact ha)

theorem density (hs : 0 < S) (hG : 0 < G) (h₀ : 0 < v₀) (A : ℝ → Set ℝ)
    (ha : ∀ v ≥ v₀, G ≤ 2*v/S ∧ Set.Icc G (2*v/S) ⊆ A v) :
    Tendsto (fun v => volume.real (A v ∩ Set.Icc 0 (2*v/S)) / (2*v/S))
      atTop (𝓝 1) := by
  have hv : Tendsto (fun v : ℝ => 2*v/S) atTop atTop :=
    ((tendsto_id (α:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_div_const hs
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=G)).div_atTop hv)
  rw [sub_zero] at hl
  have h : ∀ᶠ v in atTop, 1 - G/(2*v/S) ≤ volume.real (A v ∩ Set.Icc 0 (2*v/S)) / (2*v/S) ∧
      volume.real (A v ∩ Set.Icc 0 (2*v/S)) / (2*v/S) ≤ 1 :=
    (eventually_ge_atTop v₀).mono fun v h' =>
      sandwich hs hG (h₀.trans_le h') (ha v h').1 _ (ha v h').2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (h.mono fun _ hh => hh.1) (h.mono fun _ hh => hh.2)

end Phase

end Sweep
