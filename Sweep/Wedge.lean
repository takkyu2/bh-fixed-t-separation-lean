module

public import Sweep.FullPair
public import Sweep.CommonMass

/-! # A single interval at every fixed temperature below a common threshold -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem common_wedge :
    ∃ σ G v₀ p : ℝ, 2048 ≤ σ ∧ 1 ≤ G ∧ 2^45 ≤ v₀ ∧ 0 < p ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧ ∀ g ∈ Set.Icc G (2*v/σ),
        p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
        (∀ᶠ L : ℕ in atTop, p ≤ P₂ v g L ∧ 31/32 ≤ tail v g (L^2) L) ∧
        ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) := by
  obtain ⟨a,b,u,ha,hb,hu,hm,h'⟩ := open_mass
  obtain ⟨s,r,p,hs,hr,hp,h⟩ := Mott.Marked.full_pair
  let S := max a s
  let D := max b r⁻¹
  have hd : 1 ≤ D := hb.trans (le_max_left _ _)
  have hS : 0 < S := lt_of_lt_of_le (by linarith : 0 < a) (le_max_left _ _)
  have hsmall : Tendsto (fun L : ℕ => 1 / ((L^3:ℕ):ℝ)) atTop (𝓝 0) := by
    simp only [Nat.cast_pow,one_div]
    exact (tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine ⟨S,D,max u (S*D),p/2,ha.trans (le_max_left _ _),hd,hu.trans (le_max_left _ _),
    half_pos hp,?_⟩
  intro v hv
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hv
  have hvp : 0 < v := by linarith only [hu,hv]
  refine ⟨(le_div_iff₀ hS).mpr (by linarith only [hv']),?_⟩
  intro g hg
  have hg' : 0 < g := zero_lt_one.trans_le (hd.trans hg.1)
  have he : g ∈ Set.Icc b (2*v/a) :=
    ⟨(le_max_left _ _).trans hg.1,hg.2.trans (div_le_div_of_nonneg_left
      (by positivity) (by linarith) (le_max_left _ _))⟩
  have hi : g⁻¹ ≤ r := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hr)
      (show r⁻¹ ≤ g from (le_max_right _ _).trans hg.1)
  have ht : s ≤ 2*v/g := (le_max_right a s).trans
    ((le_div_iff₀ hg').mpr (by linarith only [(le_div_iff₀ hS).mp hg.2]))
  have hf : ∀ᶠ L : ℕ in atTop, p/2 ≤ P₂ v g L ∧ 31/32 ≤ tail v g (L^2) L := by
    filter_upwards [h _ ht _ (inv_pos.mpr hg') hi,hsmall.eventually (gt_mem_nhds (half_pos hp)),hm]
        with L hL h₁ h₂
    refine ⟨?_,h₂ v hv g he⟩
    rw [pair_eq v hg',← exchange_time v hg']
    linarith only [hL,h₁]
  have hP : p/2 ≤ Pminus v g := le_liminf_of_le (pair_upper hvp.le hg'.le).isCoboundedUnder_ge
    (hf.mono fun _ hL => hL.1)
  obtain ⟨hl,hu',hY⟩ := (h' v hv).2 g he
  exact ⟨hP,hl,hu',hf,fun i => ⟨⟨hg',(hY i).1,(half_pos hp).trans_le hP⟩,(hY i).2⟩⟩

end Sweep
