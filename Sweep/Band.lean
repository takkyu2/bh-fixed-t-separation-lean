module

public import Sweep.Charge
public import Sweep.Limits
public import Sweep.Dyadic

/-! # A simultaneous interval of normal exchange at one fixed physical temperature -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


variable {S B a p R : ℝ}

theorem split (hv : 0 ≤ v) (hg : 0 < g) (i : Axis) (L : ℕ) :
    I v g i L + J v g i L = total v g i L := by
  rw [I_eq _ hg, J_eq _ hg, total_eq _ hg]
  exact Mott.Wind.split L (inv_pos.mpr hg).le (mul_nonneg hv hg.le) i

theorem inside (hs : 2048 ≤ S) (hb : S ≤ B) (hR : 0 < R) (hv : B * max G R⁻¹ ≤ v)
    (hg : g ∈ Set.Icc (2*v/B) (2*v/S)) :
    2*G ≤ g ∧ 0 < g ∧ g⁻¹ ≤ R ∧ 2*v/g ∈ Set.Icc S B := by
  have hs' : 0 < S := by linarith
  have hb' := hs'.trans_le hb
  have hm : 2 * max G R⁻¹ ≤ g := by
    apply le_trans _ hg.1
    rw [le_div_iff₀ hb']
    linarith
  have hg' : 2*G ≤ g := le_trans (by gcongr; exact le_max_left _ _) hm
  have h : 0 < g := lt_of_lt_of_le (mul_pos zero_lt_two G_pos) hg'
  have h₁ : R⁻¹ ≤ g := by linarith [le_max_right G R⁻¹,inv_pos.mpr hR]
  refine ⟨hg',h,?_,(le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_⟩
  · simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hR) h₁
  · linarith [(le_div_iff₀ hs').mp hg.2]
  · linarith [(div_le_iff₀ hb').mp hg.1]

def windCost : ℝ := 4 * Mott.Catalogue.comparison

theorem windCost_pos : 0 < windCost :=
  mul_pos (by norm_num) Mott.Catalogue.comparison_pos

theorem winding_decay (hL : 3 ≤ L) (hg : G ≤ g) (ht : 2048 ≤ 2*v/g)
    (hu : 2*v/g ≤ B) (hb : 48 * (B / Mott.strength^2) ≤ L) (i : Axis) :
    0 ≤ total v g i L ∧ total v g i L ≤ windCost * Real.exp (-(L:ℝ)) := by
  have hp := G_pos.trans_le hg
  have hr : g⁻¹ ≤ Mott.strength := by
    simpa only [G,Mott.strength,inv_inv] using inv_anti₀ G_pos hg
  have h := Mott.Wind.total_point ht (inv_pos.mpr hp) hr hL
    (le_trans (by gcongr) hb) i
  have hv : 0 < v := by linarith [(le_div_iff₀ hp).mp ht]
  rw [exchange_time v hp, Mott.Wind.split _ (inv_pos.mpr hp).le (mul_pos hv hp).le] at h
  rw [total_eq _ hp]
  exact h

/-- The side threshold here is independent of both v and g on the indicated wedge. -/
theorem segment_finite (hs : 2048 ≤ S) (hb : S ≤ B)
    (h : Mott.Wind.ScaleChoice.Segment S B) :
    ∃ v₀ c p : ℝ, 2^45 ≤ v₀ ∧ 0 < c ∧ 0 < p ∧
      (∀ v ≥ v₀, 2*G ≤ 2*v/B) ∧
      ∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc (2*v/B) (2*v/S),
        p ≤ P₂ v g L ∧ 31/32 ≤ tail v g (L^2) L ∧
        ∀ i, c*(2*v/g) ≤ I v g i L / L ∧
          0 ≤ total v g i L ∧ total v g i L ≤ windCost * Real.exp (-(L:ℝ)) := by
  obtain ⟨R,a,p,hR,ha,hp,he⟩ := h
  have hs' : 0 < S := by linarith
  have hb' := hs'.trans_le hb
  let v₀ := max (2^45) (B * max G R⁻¹)
  refine ⟨v₀,a/B,p/2,le_max_left _ _,div_pos ha hb',half_pos hp,?_,?_⟩
  · intro v hv
    have hx : B * G ≤ v := (mul_le_mul_of_nonneg_left (le_max_left _ _) hb'.le).trans
      ((le_max_right _ _).trans hv)
    rw [le_div_iff₀ hb']
    linarith
  filter_upwards [he, eventually_ge_atTop 3, (small_volume_term 1).eventually
    (gt_mem_nhds (half_pos hp)), tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (48 * (B / Mott.strength^2)))] with L hL hl h₁ h₂
  intro v hv g hg
  obtain ⟨hx,hg',hr,ht⟩ := inside hs hb hR ((le_max_right _ _).trans hv) hg
  obtain ⟨hpair,htail,hwind⟩ := hL _ ht _ (inv_pos.mpr hg') hr
  rw [exchange_time v hg'] at hpair htail hwind
  rw [pair_eq v hg',tail_eq v hg']
  refine ⟨by linarith only [hpair,h₁], htail, fun i => ⟨?_,
    winding_decay hl (by linarith [G_pos]) (hs.trans ht.1) ht.2 h₂ i⟩⟩
  rw [I_eq v hg']
  exact le_trans ((mul_le_mul_of_nonneg_left ht.2 (div_pos ha hb').le).trans_eq
    (div_mul_cancel₀ a hb'.ne')) (hwind i)

end Sweep
