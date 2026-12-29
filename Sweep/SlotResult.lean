module

public import Sweep.SlotOptimize

/-! # Localization of individual winding above moving cutoffs -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


set_option maxHeartbeats 800000 in
theorem localized_result :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ a : ℕ,
        (∀ᶠ L : ℕ in atTop, ∀ ρ ≥ (0:ℝ), ∀ i,
          0 ≤ (I v g i L - macroI v g ρ i L) / L ∧
          (I v g i L - macroI v g ρ i L) / L ≤ (Nat.log 2 L:ℝ)^a * ((Real.sqrt L)⁻¹ + ρ)) ∧
        ∀ ρ : ℕ → ℝ, (∀ᶠ L in atTop, 0 ≤ ρ L) →
          Tendsto (fun L : ℕ => (Nat.log 2 L:ℝ)^a * ρ L) atTop (𝓝 0) → ∀ i,
          Tendsto (fun L : ℕ => (I v g i L - macroI v g (ρ L) i L) / L) atTop (𝓝 0) ∧
          Tendsto (fun L : ℕ => macroI v g (ρ L) i L / I v g i L) atTop (𝓝 1) := by
  obtain ⟨s,G,c,hs,hg,hc,h⟩ := exponent_one
  obtain ⟨t,δ,_,hd,ht⟩ := Mott.Profile.short_wedge
  refine ⟨max s t,max G δ⁻¹,hs.trans (le_max_left _ _),hg.trans (le_max_left _ _),?_⟩
  intro v hv g hG hS
  obtain ⟨hG,hd'⟩ := max_le_iff.mp hG
  obtain ⟨hs',ht'⟩ := max_le_iff.mp hS
  have hg' : 0 < g := by linarith
  have hv' : 1 ≤ v := by
    have h₀ := (le_div_iff₀ hg').mp (hs.trans hs')
    linarith
  obtain ⟨b,hb⟩ := ht _ ht' _ (inv_pos.mpr hg') ((inv_le_comm₀ hg' hd).mpr hd')
    v g hv' (hg.trans hG) rfl (exchange_time v hg')
  obtain ⟨a,hw,_⟩ := h v hv g hG hs'
  have hp : 0 < c * (2*v/g) := by positivity
  let d := 1+a+b*2
  have hu : ∀ᶠ L : ℕ in atTop, ∀ ρ ≥ (0:ℝ), ∀ i,
      0 ≤ (I v g i L - macroI v g ρ i L) / L ∧
      (I v g i L - macroI v g ρ i L) / L ≤ (Nat.log 2 L:ℝ)^d * ((Real.sqrt L)⁻¹ + ρ) := by
    filter_upwards [hw,hb,eventually_ge_atTop (2^16:ℕ)] with L hx hl hL
    intro ρ hr i
    obtain ⟨ho,he⟩ := slot_part hv.le hg'.le i ρ L
    refine ⟨div_nonneg (sub_nonneg.mpr he) (by positivity),?_⟩
    have hn : 16 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hL
    have hn' : (16:ℝ) ≤ Nat.log 2 L := by exact_mod_cast hn
    have h₁ : 1 ≤ (Nat.log 2 L)^b := Nat.one_le_pow _ _ (by omega)
    have h₂ : 1 ≤ (Nat.log 2 L:ℝ)^a := one_le_pow₀ (by linarith)
    have h₃ := (div_le_div_of_nonneg_right (sub_le_self _ ho) (Nat.cast_nonneg (α:=ℝ) L)).trans
      (hx i).2.2
    have h₄ := slot_opt (L := L) (by omega) h₁ h₂ h₃ hr (by
      intro H h₁ h₂ h₃ hi
      rw [Nat.cast_pow] at hi ⊢
      exact hl H h₁ h₂ h₃ ρ hr hi i)
    rw [Nat.cast_pow] at h₄
    refine h₄.trans ?_
    unfold d
    rw [pow_add,pow_add,pow_mul,pow_one]
    gcongr
  refine ⟨d,hu,fun ρ hr ht i => ?_⟩
  have h₁ := (log_power_zero d (δ:=1/2) (by norm_num)).add ht
  have h₂ : Tendsto (fun L : ℕ => (I v g i L - macroI v g (ρ L) i L) / L) atTop (𝓝 0) := by
    simp only [zero_add,div_eq_mul_inv,← mul_add] at h₁
    refine squeeze_zero' ?_ ?_ h₁
    · filter_upwards [hu,hr] with L hL hρ using (hL _ hρ i).1
    filter_upwards [hu,hr] with L hL hρ
    simpa only [Real.sqrt_eq_rpow,div_eq_mul_inv] using (hL _ hρ i).2
  refine ⟨h₂,?_⟩
  have h₃ := h₂.div_const (c * (2*v/g))
  rw [zero_div] at h₃
  have h₄ : Tendsto (fun L : ℕ => 1 - macroI v g (ρ L) i L / I v g i L) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ h₃
    · filter_upwards with L
      obtain ⟨ha,hb⟩ := slot_part hv.le hg'.le i (ρ L) L
      exact sub_nonneg.mpr (div_le_one_of_le₀ hb (ha.trans hb))
    filter_upwards [hw,hu,hr,eventually_gt_atTop 0] with L hl hm hn hL
    have hj := (hl i).1.trans (hl i).2.1
    have hi := hp.trans_le hj
    have hx := (div_pos_iff_of_pos_right (by positivity)).mp hi
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (hm _ hn i).1 hp hj)
    field_simp
  simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub h₄

end Sweep
