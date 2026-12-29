module

public import Sweep.WideEvent
public import Sweep.WideMono
public import Sweep.BalanceDecay
public import Sweep.Band

/-! # Uniform loss under the simultaneous balance restriction -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d ρ q : ℝ}

variable {S B : ℝ}

theorem overhead_probability (hl : 0 < L) (hv : 0 < v) (hg : 0 ≤ g)
    (i : Axis) (ht : total v g i L ≤ windCost * Real.exp (-(L:ℝ))) :
    total v g i L + payment v g L ≤ overhead 1 windCost L := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hc : 1 ≤ cap 1 L := by
    rw [cap,one_mul]
    exact one_le_pow₀ (one_le_pow₀ hL)
  have ha := windCost_pos
  exact add_le_add (ht.trans (le_mul_of_one_le_left (by positivity) hc))
    ((payment_le L hv.le hg).trans (le_mul_of_one_le_left (by positivity)
      (hc.trans (le_add_of_nonneg_right (by positivity)))))

theorem interval_probability {a p : ℝ} (hS : 2048 ≤ S) (hB : S ≤ B)
    (ha : 0 < a) (hp : 0 < p) (ρ : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ v > (0:ℝ), ∀ g ≥ G, 2*v/g ∈ Set.Icc S B →
      ∀ i, p ≤ chance v g ρ (a*L) i L →
      p/2 ≤ macroProb v g (price v g) ρ (a/B*(2*v/g)*L) i L := by
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) (hS.trans hB)
  filter_upwards [overhead_small 1 windCost,eventually_ge_atTop 3,
    Mott.Wind.exponential_small (show (0:ℝ) < 1/2 by norm_num) 1 (half_pos hp),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (48 * (B / Mott.strength^2)))] with L he hL hx h₁
  have hl : 0 < L := by omega
  rw [one_mul,show -(1/2:ℝ)*L = -(L:ℝ)/2 by ring] at hx
  intro v hv g hg ht i h
  have hg' := G_pos.trans_le hg
  have hq : 0 < a/B*(2*v/g)*L := by positivity
  have ht' := (winding_decay hL hg (hS.trans ht.1) ht.2 h₁ i).2
  have hh := ((overhead_probability hl hv hg'.le i ht').trans he).trans hx.le
  have ha' : a/B*(2*v/g) ≤ a :=
    (mul_le_mul_of_nonneg_left ht.2 (div_pos ha hb).le).trans_eq (div_mul_cancel₀ _ hb.ne')
  have hi := (h.trans (chance_mono hv.le hg'.le le_rfl
    (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _)) i L)).trans
      (chance_le hl hv hg'.le hq ρ i)
  linarith only [hh,hi]

end Kernel
end Sweep

