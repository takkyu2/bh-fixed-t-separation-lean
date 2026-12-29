module

public import Sweep.Band

/-! # Individual windings on a common exchange interval and cancellation by cross terms -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


variable {S B a p : ℝ}

theorem wind_cancel (hv : 0 ≤ v) (hg : 0 < g) (ha : 0 < a)
    (h : ∀ᶠ L : ℕ in atTop, ∀ i, a ≤ I v g i L / L ∧
      0 ≤ total v g i L ∧ total v g i L ≤ windCost * Real.exp (-(L:ℝ))) :
    (∀ᶠ L : ℕ in atTop, ∀ i, J v g i L / L ≤ -(a/2)) ∧
    (∀ i, Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1))) := by
  have hle : ∀ᶠ L : ℕ in atTop, ∀ i, a ≤ I v g i L / L ∧
      0 ≤ (I v g i L + J v g i L) / L ∧
      (I v g i L + J v g i L) / L ≤ windCost * Real.exp (-1 * (L:ℝ)) := by
    filter_upwards [h,eventually_ge_atTop 1] with L hL hl
    have hp : (1:ℝ) ≤ L := by exact_mod_cast hl
    intro i
    obtain ⟨h₁,h₂,h₃⟩ := hL i
    rw [split hv hg, neg_one_mul]
    exact ⟨h₁,div_nonneg h₂ (Nat.cast_nonneg _),(div_le_self h₂ hp).trans h₃⟩
  constructor
  · filter_upwards [hle,Mott.Wind.exponential_small one_pos windCost (half_pos ha)]
      with L hL hs
    intro i
    obtain ⟨h₁,_,h₂⟩ := hL i
    rw [add_div] at h₂
    linarith
  intro i
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hle,Mott.Wind.exponential_small one_pos windCost (mul_pos he ha),
    eventually_gt_atTop 0] with L hL hs hl
  obtain ⟨hi,h₀,h₁⟩ := hL i
  have hp := ha.trans_le hi
  have hl' : (0:ℝ) < L := Nat.cast_pos.mpr hl
  have hj : 0 < I v g i L := by simpa using (lt_div_iff₀ hl').mp hp
  have heq : J v g i L / I v g i L + 1 =
      ((I v g i L + J v g i L) / L) / (I v g i L / L) := by
    field_simp
    ring
  rw [Real.dist_eq,sub_neg_eq_add,heq,abs_of_nonneg (div_nonneg h₀ hp.le),div_lt_iff₀ hp]
  exact h₁.trans_lt (hs.trans_le (mul_le_mul_of_nonneg_left hi he.le))

def IntervalResult (S B : ℝ) : Prop :=
  ∃ v₀ c p : ℝ, 2^45 ≤ v₀ ∧ 0 < c ∧ 0 < p ∧
    ∀ v ≥ v₀, 2*G ≤ 2*v/B ∧ ∀ g ∈ Set.Icc (2*v/B) (2*v/S),
      p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
      (∀ᶠ L : ℕ in atTop, 31/32 ≤ tail v g (L^2) L ∧
        ∀ i, c*(2*v/g) ≤ I v g i L / L ∧ J v g i L / L ≤ -(c*(2*v/g)/2) ∧
          0 ≤ total v g i L ∧ total v g i L ≤ windCost * Real.exp (-(L:ℝ))) ∧
      ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
        Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1))

theorem segment_result (hs : 2048 ≤ S) (hb : S ≤ B)
    (h : Mott.Wind.ScaleChoice.Segment S B) : IntervalResult S B := by
  obtain ⟨v₀,c,p,h₀,hc,hp,hG,he⟩ := segment_finite hs hb h
  refine ⟨v₀,c,p,h₀,hc,hp,fun v hv => ⟨hG v hv,fun g hg => ?_⟩⟩
  have hx : G ≤ g := (show G ≤ 2*G by linarith [G_pos]).trans ((hG v hv).trans hg.1)
  have hg' := G_pos.trans_le hx
  have hv' : 512 ≤ v := (by norm_num : (512:ℝ) ≤ 2^45).trans (h₀.trans hv)
  have hvp : 0 < v := by linarith
  have hl := he.mono fun _ hL => hL v hv g hg
  have ha : 0 < c*(2*v/g) := by positivity
  have hm : p ≤ Pminus v g := le_liminf_of_le (pair_upper hvp.le hg'.le).isCoboundedUnder_ge
    (hl.mono fun _ hL => hL.1)
  have ht := area_to_θ hvp.le hg'.le (hl.mono fun _ hL => hL.2.1)
  obtain ⟨hj,hj'⟩ := wind_cancel hvp.le hg' ha (hl.mono fun _ hL => hL.2.2)
  refine ⟨hm,ht,ht.trans (θ_order hvp.le hg'.le),?_,fun i =>
    ⟨⟨hg',charge_vanish hv' hx i,hp.trans_le hm⟩,charge_limit hv' hx i,hj' i⟩⟩
  filter_upwards [hl,hj] with L hL hJ
  exact ⟨hL.2.1, fun i => ⟨(hL.2.2 i).1,hJ i,(hL.2.2 i).2⟩⟩

theorem intervals : ∃ S : ℝ, 2048 ≤ S ∧ ∀ B ≥ S, IntervalResult S B := by
  obtain ⟨S,hS,h⟩ := Mott.Wind.ScaleChoice.compact_lower
  exact ⟨S,hS,fun B hb => segment_result hS hb (h B hb)⟩

end Sweep
