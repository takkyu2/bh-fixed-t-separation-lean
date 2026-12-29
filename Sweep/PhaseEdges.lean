module

public import Sweep.PhaseCooling

/-! # Recovering the edge ratio and response bounds in the ordinary exchange phase -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem phase_ratio (i : Axis) :
    Tendsto (fun v => sSup (macroscopic v) / sSup (sf v i)) atTop atTop := by
  have hs : Tendsto (fun v : ℝ => 2*v/Real.sqrt v) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.const_mul_atTop zero_lt_two).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv
    rw [eq_div_iff (Real.sqrt_pos_of_pos hv).ne',mul_assoc,Real.mul_self_sqrt hv.le]
  obtain ⟨_,_,hp,hy,_⟩ := full_cooling Real.sqrt Real.tendsto_sqrt_atTop hs
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.atTop_div_const G_pos)
  filter_upwards [eventually_ge_atTop (2^45:ℝ),hp.eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),hy] with v hv ht hz
  have hn : Real.sqrt v ∈ normal v i :=
    ⟨Real.sqrt_pos_of_pos (by linarith), (hz i).limsup_eq, ht⟩
  obtain ⟨hl,hu⟩ := sf_range hv i
  have h₁ : 0 < sSup (sf v i) := (by norm_num : (0:ℝ) < 1/2^26).trans_le hl
  have h₂ := (bounds_of_normal hv i hn).1
  have h₃ := hn.1.le.trans h₂
  gcongr

theorem phase_response :
    ∃ σ G c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ κ : ℝ, 0 < κ ∧
        c*(2*v/g) ≤ κ ∧ 4*c/g ≤ 2*κ/v ∧
        (∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i : Axis, Tendsto (fun L : ℕ => I v g i L / L) atTop (𝓝 κ) ∧
          Tendsto (fun L : ℕ => J v g i L / L) atTop (𝓝 (-κ)) ∧
          Tendsto (fun L : ℕ => (I v g i L - J v g i L) / (v*L)) atTop (𝓝 (2*κ/v)) ∧
          Tendsto (Y v g i) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := full_result
  obtain ⟨s,B,_,hs,hB,_,_,hp,_⟩ := h (1/32) (by norm_num)
  obtain ⟨r,D,_,_,A,_,_,_,_,hA,hw⟩ := common_winding
  refine ⟨max s r,max B D,c,A,hs.trans (le_max_left _ _),hB.trans (le_max_left _ _),hc,hA,?_⟩
  intro v hv g hg ht
  obtain ⟨hg₀,hg₁⟩ := max_le_iff.mp hg
  obtain ⟨ht₀,ht₁⟩ := max_le_iff.mp ht
  obtain ⟨_,_,κ,_,_,hk,hl,_,_,hi⟩ := (hp v hv g hg₀ ht₀).1
  obtain ⟨_,_,_,he,_⟩ := hw v hv g hg₁ ht₁
  refine ⟨κ,hk,hl,?_,he.mono (fun _ hL i => (hL.2.2 i).2.2.2),
    fun i => ⟨(hi i).2.1,(hi i).2.2.1,(hi i).2.2.2,(hi i).1⟩⟩
  rw [le_div_iff₀ hv]
  calc
    4*c/g*v = 2*(c*(2*v/g)) := by ring
    _ ≤ 2*κ := by gcongr

end Sweep
