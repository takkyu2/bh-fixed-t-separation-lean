module

public import Sweep.UniformTail
public import Sweep.Band

/-! # A temperature-independent left endpoint for the infinite-cycle mass -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem open_mass :
    ∃ σ G v₀ : ℝ, 2048 ≤ σ ∧ 1 ≤ G ∧ 2^45 ≤ v₀ ∧
      (∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc G (2*v/σ), 31/32 ≤ tail v g (L^2) L) ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧ ∀ g ∈ Set.Icc G (2*v/σ),
        31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
        ∀ i, Yplus v g i = 0 ∧ Tendsto (Y v g i) atTop (𝓝 0) := by
  obtain ⟨S,R,hS,hR,he⟩ := Mott.Marked.uniform_tail
  let D := max G R⁻¹
  let v₀ := max (2^45) (S * D)
  have hd : G ≤ D := le_max_left _ _
  have hs : 0 < S := by linarith
  have hm : ∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc D (2*v/S),
      31/32 ≤ tail v g (L^2) L := by
    filter_upwards [he] with L hL
    intro v _ g hg
    have hp := G_pos.trans_le (hd.trans hg.1)
    have hr : g⁻¹ ≤ R := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hR)
        (show R⁻¹ ≤ g from (le_max_right _ _).trans hg.1)
    have ht : S ≤ 2*v/g :=
      (le_div_iff₀ hp).mpr (by linarith only [(le_div_iff₀ hs).mp hg.2])
    rw [tail_eq v hp,← exchange_time v hp]
    exact hL _ ht _ (inv_pos.mpr hp) hr
  refine ⟨S,D,v₀,hS,G_one.trans hd,le_max_left _ _,hm,fun v hv => ⟨?_,?_⟩⟩
  · rw [le_div_iff₀ hs]
    linarith only [(show S * D ≤ v from (le_max_right _ _).trans hv)]
  intro g hg
  have hw : 512 ≤ v := (show (512:ℝ) ≤ 2^45 by norm_num).trans ((le_max_left _ _).trans hv)
  have hp := hd.trans hg.1
  have ht := area_to_θ (v := v) (g := g) (by linarith)
    (G_pos.le.trans hp) (hm.mono fun _ hL => hL v hv g hg)
  exact ⟨ht,ht.trans (θ_order (by linarith) (G_pos.le.trans hp)),fun i =>
    ⟨charge_vanish hw hp i,charge_limit hw hp i⟩⟩

end Sweep

