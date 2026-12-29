module

public import Sweep.FourthWedge
public import Sweep.ScaleResult
public import Sweep.BalanceSum

/-! # Exact exponent of the second moment of the physical winding statistic -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem I2_hasSum (hL : 3 ≤ L) (v : ℝ) (hg : 0 < g) (i : Axis) :
    HasSum (block v g (L := L) (fun _ h => (Kernel.energy i h)^2)) (I2 v g i L) :=
  (I2_sum hL v hg i).summable.hasSum

theorem square_I (hL : 3 ≤ L) (hv : 0 ≤ v) (hg : 0 < g) (i : Axis) :
    I v g i L ^ 2 ≤ I2 v g i L := by
  let a := I v g i L
  have hh : 2*a*I v g i L ≤ I2 v g i L + a^2*1 := by
    refine hasSum_le (fun n => ?_) ((Kernel.energy_sum hv hg.le i L).mul_left (2*a))
      ((I2_hasSum hL v hg i).add ((mass_sum hv hg.le L).mul_left (a^2)))
    simp only [block,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun h _ => ?_
    linarith only [mul_nonneg (mass_nonneg hv hg.le h) (sq_nonneg (Kernel.energy i h-a))]
  unfold a at hh
  linarith only [hh]

theorem power_two {x : ℕ → ℝ} {c : ℝ} {a : ℕ} (hc : 0 < c)
    (h : ∀ᶠ L in atTop, (c*L)^2 ≤ x L ∧ x L ≤ (L:ℝ)^2 * (Nat.log 2 L:ℝ)^a) :
    Tendsto (fun L : ℕ => Real.log (x L) / Real.log L) atTop (𝓝 2) := by
  have hh := h.and (eventually_gt_atTop 1)
  have h₁ := power_one (x := fun L => x L / L) (a := a) (pow_pos hc 2)
    (hh.mono fun L hL => by
      have : 0 < L := by omega
      rw [div_div,← sq,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),← mul_pow,mul_comm _ ((L:ℝ)^2)]
      exact hL.1)
  rw [show (2:ℝ) = 1+1 by norm_num]
  refine (h₁.add_const 1).congr' ?_
  filter_upwards [hh] with L hL
  have hp : 1 < (L:ℝ) := by exact_mod_cast hL.2
  have hx : 0 < x L := lt_of_lt_of_le (by positivity) hL.1.1
  rw [Real.log_div hx.ne' (by positivity),sub_div,div_self (Real.log_pos hp).ne',sub_add_cancel]

theorem squared_result :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ a : ℕ,
        (∀ᶠ L : ℕ in atTop, ∀ i, (c*(2*v/g)*L)^2 ≤ I v g i L ^ 2 ∧
          I v g i L ^ 2 ≤ I2 v g i L ∧ I2 v g i L ≤ (L:ℝ)^2 * (Nat.log 2 L:ℝ)^a) ∧
        ∀ i : Axis, Tendsto (fun L : ℕ => Real.log (I2 v g i L) / Real.log L) atTop (𝓝 2) := by
  obtain ⟨s,G,c,hs,hg,hc,h⟩ := exponent_one
  obtain ⟨t,δ,_,hd,ht⟩ := Mott.Profile.fourth_wedge
  refine ⟨max s t,max G δ⁻¹,c,hs.trans (le_max_left _ _),hg.trans (le_max_left _ _),hc,?_⟩
  intro v hv g hG hS
  obtain ⟨hG,hd'⟩ := max_le_iff.mp hG
  obtain ⟨hs',ht'⟩ := max_le_iff.mp hS
  have hg' : 0 < g := by linarith
  have hv' : 1 ≤ v := by
    have h₀ := (le_div_iff₀ hg').mp (hs.trans hs')
    linarith
  obtain ⟨a,ha⟩ := ht _ ht' _ (inv_pos.mpr hg') ((inv_le_comm₀ hg' hd).mpr hd')
    v g hv' (hg.trans hG) rfl (exchange_time v hg')
  obtain ⟨_,hw,_⟩ := h v hv g hG hs'
  have hp : 0 < c * (2*v/g) := by positivity
  have hu : ∀ᶠ L : ℕ in atTop, ∀ i, (c*(2*v/g)*L)^2 ≤ I v g i L ^ 2 ∧
      I v g i L ^ 2 ≤ I2 v g i L ∧ I2 v g i L ≤ (L:ℝ)^2 * (Nat.log 2 L:ℝ)^a := by
    filter_upwards [ha,hw,eventually_ge_atTop 3] with L hl hx hL
    intro i
    have he := (hx i).1.trans (hx i).2.1
    exact ⟨pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp he) 2,
      square_I hL hv.le hg' i,hl i⟩
  exact ⟨a,hu,fun i => power_two (a := a) hp (hu.mono fun _ hn =>
    ⟨(hn i).1.trans (hn i).2.1,(hn i).2.2⟩)⟩

end Sweep
