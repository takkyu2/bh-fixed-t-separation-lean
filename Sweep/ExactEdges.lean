module

public import Sweep.OneWing
public import Sweep.SharpFreeze

/-! # A single temperature sweep including the positive ordinary-limit edges -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


set_option maxHeartbeats 800000 in
theorem strong_separation :
    ∃ σ G v₀ c A B b d : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 2^45 ≤ v₀ ∧
      0 < c ∧ 0 < A ∧ 0 < B ∧ 0 < b ∧ 0 < d ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧
        (∀ i, 1/2^26 ≤ sSup (sf v i) ∧ 0 ≤ sSup (positiveLimit (fun g => Y v g i)) ∧
          sSup (positiveLimit (fun g => Y v g i)) ≤ sSup (sf v i) ∧
          sSup (sf v i) ≤ 10^19 ∧ G < 2*v/σ ∧
          2*v/σ ≤ sSup (positiveLimit (P₂ v)) ∧
          sSup (positiveLimit (P₂ v)) ≤ sSup (macroscopic v) ∧
          sSup (macroscopic v) ≤ sSup (ordinaryCycles v) ∧
          sSup (ordinaryCycles v) = sSup (infiniteCycles v) ∧
          sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) ∧
          ∀ t : ℝ, 0 < t → t * sSup (sf v i) < t * sSup (positiveLimit (P₂ v))) ∧
        (∀ g ∈ Set.Icc (2^18/v) (1/2^26), ∀ i, 161/100 ≤ liminf (Y v g i) atTop) ∧
        (∀ g ≥ G,
          (∃ f : ℕ → ℝ, (∀ k, Tendsto (tail v g k) atTop (𝓝 (f k))) ∧
            Tendsto f atTop (𝓝 (θminus v g))) ∧ θminus v g = θplus v g ∧
            ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
        (∀ g ∈ Set.Icc G (2*v/σ),
          31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
          Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)) ∧ 961/2048 ≤ Pminus v g ∧
          (∀ p : ℝ, 0 < p →
            Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (L^2) π - θminus v g|^p)
              atTop (𝓝 0)) ∧
          (∀ p : ℝ, ∀ hp : 1 < p, RankLimit v g p hp) ∧
          (∀ᶠ L : ℕ in atTop, ∀ i, c*(2*v/g) ≤ I v g i L / L ∧
            J v g i L / L ≤ -(c*(2*v/g)) ∧ 4*c/g ≤ (I v g i L - J v g i L) / (v*L) ∧
            0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
          ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
            Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1))) ∧
        ∀ g ≥ 2*v/Real.log (9/7), θminus v g = 0 ∧ θplus v g = 0 ∧
          Tendsto (P₂ v g) atTop (𝓝 0) ∧ (∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
          (∀ L : ℕ, 3 ≤ L → (∀ k, tail v g k L ≤ B * Real.exp (-b*k)) ∧
            P₂ v g L ≤ (B/(1-Real.exp (-b)))/((L^3:ℕ):ℝ)) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 19 ≤ L → ∀ i,
            0 ≤ I v g i L ∧ 0 ≤ total v g i L ∧
            I v g i L + total v g i L ≤ C * Real.exp (-d * L) := by
  obtain ⟨σ,G,c,A,hσ,hG,hc,hA,h⟩ := all_on_wedge
  obtain ⟨B,b,u,hB,hb,hu,hr⟩ := sharp_right
  obtain ⟨a,d,_,hd,hw⟩ := sharp_windings
  obtain ⟨_,s,_,_,hy⟩ := sharp_T0
  refine ⟨σ,G,max u (max a (max s (σ*G))),c,A,B,b,d,hσ,hG,hu.trans (le_max_left _ _),
    hc,hA,hB,hb,hd,?_⟩
  intro v hv
  simp only [max_le_iff] at hv
  have hv' := hu.trans hv.1
  have hv₀ : 0 < v := by linarith only [hv']
  have hv₁ : 1 ≤ v := by linarith only [hv']
  have hσ' : 0 < σ := by linarith only [hσ]
  have he : 2*G ≤ 2*v/σ := (le_div_iff₀ hσ').mpr (by linarith only [hv.2.2.2])
  have hn : G < 2*v/σ := lt_of_lt_of_le (by linarith only [hG]) he
  have hs (g) (hg : g ∈ Set.Icc G (2*v/σ)) :=
    h v hv₀ g hg.1 ((le_div_iff₀ (show 0 < g by linarith only [hg.1,hG])).mpr
      (by rw [mul_comm]; exact (le_div_iff₀ hσ').mp hg.2))
  refine ⟨he,?_,fun _ hg i => sliding_weak hv' hg i,?_,hs,?_⟩
  · intro i
    obtain ⟨h₁,h₂,_,_,_,_,h₃⟩ := hy v hv.2.2.1 i
    obtain ⟨h₄,h₅⟩ := ordinary_sf hv' i
    obtain ⟨hl,_,_,hT,_⟩ := hs _ ⟨hn.le,le_rfl⟩
    have h₆ : 10^19 ≤ 2*v/σ := hG.trans hn.le
    have hm : 2*v/σ ∈ positiveLimit (P₂ v) :=
      ⟨by positivity,_,div_pos (pow_pos (by linarith only [hl]) _) (by norm_num),hT⟩
    obtain ⟨_,hp,hq,hj,hk⟩ := ordinary_edge hv' h₆ hm
    exact ⟨h₁,h₄,h₅,h₂,hn,hp,hq,hj.trans_eq hk.symm,hk,h₃,
      fun _ ht => mul_lt_mul_of_pos_left (((h₂.trans hG).trans_lt hn).trans_le hp) ht⟩
  · intro g hg
    have ho := ordinary_limits hv₁ (hG.trans hg)
    exact ⟨ho.1,ho.2,(insulating hv₁ (hG.trans hg)).2⟩
  intro g hg
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hr v hv.1 g hg
  exact ⟨h₃,h₂,h₄,h₅,h₁,hw v hv.2.1 g hg⟩

end Sweep
