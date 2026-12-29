module

public import Sweep.Explicit
public import Sweep.FineRight
public import Sweep.Separation
public import Sweep.Identities
public import Sweep.PairRate

/-! # Explicit sufficient constants for both positive-set endpoints -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem insulating (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
      (∀ x y : Site L, |oneBody v g x y| ≤ C * Real.exp (-c * (separation x y:ℝ))) ∧
      ∀ i, 0 ≤ Y v g i L ∧ Y v g i L ≤ C * Real.exp (-c * L)) ∧
    ∀ i, Tendsto (Y v g i) atTop (𝓝 0) := by
  obtain ⟨A,c,hA,hc,h⟩ := charge_explicit hv hg
  have hp : 0 < g := by linarith
  have h₁ : 1 ≤ g := by linarith
  have bound (L : ℕ) (hl : 3 ≤ L) (i : Axis) :
      0 ≤ Y v g i L ∧ Y v g i L ≤ g*A * Real.exp (-c * L) := by
    obtain ⟨hn,hu,_⟩ := (h L hl).2.2 i
    rw [Y_eq v hp,mul_assoc]
    exact ⟨mul_nonneg hp.le hn,mul_le_mul_of_nonneg_left hu hp.le⟩
  refine ⟨⟨g*A,c,mul_pos hp hA,hc,fun L hl => ⟨fun x y => ?_,bound L hl⟩⟩,fun i => ?_⟩
  · rw [oneBody_eq v hp]
    exact ((h L hl).2.1 x y).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hA.le h₁) (Real.exp_pos _).le)
  have he : Tendsto (fun L : ℕ => c * (L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h' : Tendsto (fun L : ℕ => g*A * Real.exp (-c * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp he).const_mul (g*A)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    ((eventually_ge_atTop 3).mono fun L hl => (bound L hl i).1)
    ((eventually_ge_atTop 3).mono fun L hl => (bound L hl i).2)

theorem sf_cap (hv : 1 ≤ v) (i : Axis) : (10:ℝ)^19 ∈ upperBounds (sf v i) := by
  intro g hg
  by_contra! he
  exact (ne_of_gt hg.2) ((insulating hv he.le).2 i).limsup_eq

theorem full_tail :
    ∃ v₀ : ℝ, 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ g ≥ 384*v, ∀ L : ℕ, 3 ≤ L →
      ∀ k, tail v g k L ≤ C * Real.exp (-(k:ℝ)/4) := by
  obtain ⟨δ,B,hδ,_,h⟩ := Mott.Short.precision_tail
  refine ⟨max (2^45) (max B δ⁻¹),le_max_left _ _,?_⟩
  intro v hv g hg L hL k
  obtain ⟨hv,hB,hg'⟩ := (max_le_iff.mp hv).imp_right max_le_iff.mp
  have hp : 0 < g := by linarith
  have h₁ : 1 ≤ g := by linarith
  have ht : v*g*(g⁻¹)^2 ≤ 1/384 := by
    field_simp
    linarith
  have hr : g⁻¹ ≤ δ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) (hg'.trans (by linarith : v ≤ g))
  rw [tail_eq v hp]
  refine (h _ (inv_pos.mpr hp).le hr _ (hB.trans
    (le_mul_of_one_le_right (by linarith) h₁)) ht L hL k).trans_eq ?_
  unfold Mott.Short.limitBound Mott.Short.prefactor C
  calc
    _ = 4 * Mott.Catalogue.comparison *
        (Real.exp (1/2 - (k:ℝ)/4) * Real.exp (1/2)) := by ring
    _ = _ := by
      rw [← Real.exp_add, mul_assoc (4 * Mott.Catalogue.comparison),← Real.exp_add]
      ring_nf

theorem right_region :
    ∃ v₀ : ℝ, 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ g ≥ 384*v,
      (∀ L : ℕ, 3 ≤ L → (∀ k, tail v g k L ≤ C * Real.exp (-(k:ℝ)/4)) ∧
        P₂ v g L ≤ 5*C/((L^3:ℕ):ℝ)) ∧
      θplus v g = 0 ∧ θminus v g = 0 ∧ Tendsto (P₂ v g) atTop (𝓝 0) ∧
      ∀ i, Tendsto (Y v g i) atTop (𝓝 0) := by
  obtain ⟨a,ha,h⟩ := full_tail
  refine ⟨max a (10^19),ha.trans (le_max_left _ _),?_⟩
  intro v hv g hg
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hv
  have hp : 0 ≤ v := by linarith
  have hq : 0 ≤ g := by linarith
  have he (k : ℕ) : ∀ᶠ L in atTop, tail v g k L ≤ C * Real.exp (-(1/4)*k) := by
    filter_upwards [eventually_ge_atTop 3] with L hl
    convert h v hv g hg L hl k using 3
    ring
  obtain ⟨h₁,h₂,h₃⟩ := vanish_of_exp hp hq (by norm_num) he
  exact ⟨fun L hl => ⟨h v hv g hg L hl,inverse_volume hp hq hl C_pos.le (h v hv g hg L hl)⟩,
    h₁,h₂,h₃,(insulating (by linarith) (by linarith)).2⟩

theorem explicit_T0 :
    ∃ S v₀ : ℝ, 2048 ≤ S ∧ 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ i : Axis,
      1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ 10^19 ∧ 10^19 < 2*v/S ∧
      2*v/S ∈ normal v i ∧ 2*v/S ≤ sSup (macroscopic v) ∧
      sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
      sSup (infiniteCycles v) ≤ 384*v := by
  obtain ⟨S,a,hs,ha,h⟩ := T0
  obtain ⟨b,_,hc⟩ := right_region
  refine ⟨S,max a (max b (S*10^19)),hs,ha.trans (le_max_left _ _),?_⟩
  intro v hv i
  obtain ⟨hv,hb,hu⟩ := (max_le_iff.mp hv).imp_right max_le_iff.mp
  obtain ⟨h₁,_,_,hn,h₂,h₃,_⟩ := h v hv i
  have hlow : 1 ≤ v := by linarith
  have hsf := (weak_limit (ha.trans hv) (show (1:ℝ)/2^26 ∈ Set.Icc (1/2^27) (1/2^26)
    by constructor <;> norm_num) i).2
  have he : 2*v/S ∈ macroscopic v := ⟨hn.1.le,hn.2.2⟩
  refine ⟨h₁,csSup_le ⟨_,hsf⟩ (sf_cap hlow i),?_,hn,h₂,h₃,
    csSup_le ⟨_,macro_subset (by linarith : 0 ≤ v) he⟩ ?_⟩
  · rw [lt_div_iff₀ (by linarith : 0 < S)]
    linarith
  intro g hg
  by_contra! hf
  exact (ne_of_gt hg.2) (hc v hb g hf.le).2.1

end Sweep
