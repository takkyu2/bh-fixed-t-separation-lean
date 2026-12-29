module

public import Sweep.FullSignal
public import Sweep.Wedge
public import Sweep.Exchange

/-! # Individual windings, ordered cross terms and their difference throughout the common interval -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem spread {c : ℝ} (hv : 0 < v) (hg : 0 < g) (hc : 0 < c) (i : Axis)
    (hI : c * (2*v/g) ≤ I v g i L / L) (hJ : J v g i L / L ≤ -(c * (2*v/g) / 2)) :
    4 * (c/2) / g ≤ (I v g i L - J v g i L) / (v * L) := by
  rw [mul_comm v, div_mul_eq_div_div,sub_div,le_div_iff₀ hv]
  have eq : 4 * (c/2) / g * v = c * (2*v/g) := by field_simp; norm_num
  have h : 0 < c * (2*v/g) := by positivity
  linarith only [hI,hJ,eq,h]

theorem common_winding :
    ∃ σ G p c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < p ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
        (∀ᶠ L : ℕ in atTop, p ≤ P₂ v g L ∧ 31/32 ≤ tail v g (L^2) L ∧
          ∀ i, c*(2*v/g) ≤ I v g i L / L ∧ J v g i L / L ≤ -(c*(2*v/g)) ∧
            4*c/g ≤ (I v g i L - J v g i L) / (v*L) ∧
            0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
          Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1)) := by
  obtain ⟨a,b,u,p,ha,hb,_,hp,hm⟩ := common_wedge
  obtain ⟨s,δ,c,_,hδ,hc,h⟩ := Mott.Wind.ScaleChoice.strip_lower
  refine ⟨max a s,max (10^19) (max G (max u (max b δ⁻¹))),p,c/2,windCost,ha.trans (le_max_left _ _),
    le_max_left _ _,hp,half_pos hc,windCost_pos,?_⟩
  intro v hv g hg ht
  obtain ⟨_,hg⟩ := max_le_iff.mp hg
  obtain ⟨hG,hg⟩ := max_le_iff.mp hg
  obtain ⟨hu,hg⟩ := max_le_iff.mp hg
  obtain ⟨hb',hd⟩ := max_le_iff.mp hg
  obtain ⟨ht,hs⟩ := max_le_iff.mp ht
  have hg' := G_pos.trans_le hG
  have h₁ := (le_div_iff₀ hg').mp ht
  have h₂ : u ≤ v := hu.trans (by nlinarith only [ha,hg',h₁])
  obtain ⟨hl,hlo,hup,hf,hY⟩ := (hm v h₂).2 g ⟨hb',(le_div_iff₀
    (by linarith only [ha] : 0 < a)).mpr (by linarith only [h₁])⟩
  have hi : g⁻¹ ≤ δ := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) hd
  have hboth : ∀ᶠ L : ℕ in atTop, ∀ i, c * (2*v/g) ≤ I v g i L / L ∧
      0 ≤ total v g i L ∧ total v g i L ≤ windCost * Real.exp (-(L:ℝ)) := by
    filter_upwards [h _ hs _ (inv_pos.mpr hg') hi, eventually_ge_atTop 3,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
        (48 * (2*v/g / Mott.strength^2)))] with L hL h₃ hx
    intro i
    refine ⟨?_,winding_decay h₃ hG (ha.trans ht) le_rfl hx i⟩
    rw [I_eq v hg',← exchange_time v hg']
    exact hL i
  obtain ⟨hj,hj'⟩ := wind_cancel hv.le hg' (by positivity) hboth
  refine ⟨hl,hlo,hup,?_,fun i => ⟨(hY i).1,(hY i).2,hj' i⟩⟩
  filter_upwards [hf,hboth,hj] with L hL hx hy
  refine ⟨hL.1,hL.2,fun i => ⟨?_,?_,spread hv hg' hc i (hx i).1 (hy i),(hx i).2⟩⟩
  · exact (mul_le_mul_of_nonneg_right (half_le_self hc.le) (by positivity)).trans (hx i).1
  · rw [div_mul_eq_mul_div]
    exact hy i

end Sweep
