module

public import Sweep.DuoLimit
public import Sweep.CommonWinding
public import Sweep.AxisHistory

/-! # The isotropic individual winding, cancellation and exchange response limits -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem intensity_result :
    ∃ σ G c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ κ : ℝ, 0 < κ ∧
        c*(2*v/g) ≤ κ ∧ 4*c/g ≤ 2*κ/v ∧
        (∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i : Axis, Tendsto (fun L : ℕ => I v g i L / L) atTop (𝓝 κ) ∧
          Tendsto (fun L : ℕ => J v g i L / L) atTop (𝓝 (-κ)) ∧
          Tendsto (fun L : ℕ => (I v g i L - J v g i L) / (v*L)) atTop (𝓝 (2*κ/v)) ∧
          Tendsto (Y v g i) atTop (𝓝 0) := by
  obtain ⟨s,G,hs,hG,h⟩ := Mott.Profile.Setup.build
  obtain ⟨t,H,p,c,A,_,_,_,hc,hA,he⟩ := common_winding
  refine ⟨max s t,max G H,c,A,hs.trans (le_max_left _ _),hG.trans (le_max_left _ _),hc,hA,?_⟩
  intro v hv g hg hv'
  obtain ⟨hg₀,hg₁⟩ := max_le_iff.mp hg
  obtain ⟨hs₀,hs₁⟩ := max_le_iff.mp hv'
  obtain ⟨B⟩ := h v hv g hg₀ hs₀
  have hg' : 0 < g := lt_of_lt_of_le (by norm_num) (hG.trans hg₀)
  obtain ⟨_,_,_,hl,ht⟩ := he v hv g hg₁ hs₁
  obtain ⟨κ,hκ⟩ := B.intensity 0
  have hlo : c*(2*v/g) ≤ κ := le_of_tendsto_of_tendsto tendsto_const_nhds hκ
    (hl.mono fun _ hL => (hL.2.2 0).1)
  have hp : 0 < κ := lt_of_lt_of_le (by positivity) hlo
  refine ⟨κ,hp,hlo,?_,hl.mono (fun _ hL i => (hL.2.2 i).2.2.2),?_⟩
  · rw [le_div_iff₀ hv]
    calc
      4*c/g*v = 2*(c*(2*v/g)) := by ring
      _ ≤ 2*κ := by gcongr
  intro i
  have hi : Tendsto (fun L : ℕ => I v g i L / L) atTop (𝓝 κ) := by
    simpa only [AxisSwap.isotropic 0 i] using hκ
  have hj : Tendsto (fun L : ℕ => J v g i L / L) atTop (𝓝 (-κ)) := by
    have hji := (ht i).2.2.mul hi
    rw [neg_one_mul] at hji
    refine hji.congr' ?_
    filter_upwards [hi.eventually (lt_mem_nhds hp)] with L hL
    have hn : I v g i L ≠ 0 := left_ne_zero_of_mul (b:=((L:ℝ)⁻¹)) (by
      rw [← div_eq_mul_inv]; exact ne_of_gt hL)
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn]
  refine ⟨hi,hj,?_,(ht i).2.1⟩
  have hk := (hi.sub hj).div_const v
  rw [sub_neg_eq_add,← two_mul] at hk
  exact hk.congr fun L => by ring

end Sweep
