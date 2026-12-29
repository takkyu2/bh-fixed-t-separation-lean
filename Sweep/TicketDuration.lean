module

public import Mott.InsertionTime
public import Sweep.TicketPanel

/-! # A window for the exchange of fixed-range pairs at the area cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512

variable {r δ Z c : ℝ} {m a M L n p J : ℕ}

theorem choose_duration (hr : 0 < r) (hd : 0 < δ) (hz : 1 ≤ Z) (hc : 0 < c)
    (ha : 0 < a) (hM : 0 < M) :
    ∃ u : ℝ, 0 < u ∧ 2*u*r ≤ 1 ∧ 2*u*a*M ≤ 1 ∧
      Z^2*((hopCost+1)*(2*u*a)*c) ≤ δ := by
  have hv : 0 < Z := by linarith
  have hp := hopCost_pos
  let d := Z^2*(hopCost+1)*2*a*c
  have h0 : 0 < d := by unfold d; positivity
  let u := min (1/(2*r)) (min (1/(2*a*M)) (δ/d))
  have h₁ : u ≤ 1/(2*r) := min_le_left _ _
  have h₂ : u ≤ 1/(2*a*M) := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : u ≤ δ/d := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u,by unfold u; positivity,?_,?_,?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp h₁]
  · linarith only [(le_div_iff₀ (by positivity)).mp h₂]
  have hl := (le_div_iff₀ h0).mp h₃
  unfold d at hl
  linarith only [hl]

theorem area_room (hr : 0 < r) (hd : 0 < δ) (hz : 1 ≤ Z) (hc : 0 < c)
    (ha : 0 < a) (hM : 0 < M) (m : ℕ) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, ((L^3:ℕ):ℝ) ≤ c*n →
      ∀ (J : ℕ) (t : ℝ), 0 < t → t ≤ u → 1 ≤ t*J →
        Nonempty (Room n (L^3) J a M (L^2) (2*m) t r Z δ) := by
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := choose_duration hr hd hz hc ha hM
  let X := Real.exp 6/(u*r)^(2*a)
  let E := Operations.cost X Z (2*m)
  have hz' : 0 < Z := zero_lt_one.trans_le hz
  have he : 0 ≤ E := by unfold E Operations.cost; positivity
  refine ⟨u,hu,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (E*c/δ^2)),eventually_gt_atTop 0] with L hl hp
  intro n hn J t ht ht' hs
  have h : InsertTime n (L^3) a M r u X Z δ := by
    refine ⟨hM,hr,hu,le_rfl,h₁,h₂,hz,hd.le,?_⟩
    have hv := hopCost_pos
    calc
      _ ≤ Z^2*((hopCost+1)*(2*u*a)*(c*n)) := by gcongr
      _ = Z^2*((hopCost+1)*(2*u*a)*c)*n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _)
  refine h.room ht ht' hs (le_self_pow₀ hz (by decide)) (by positivity) ?_
  have hL : 0 < (L:ℝ) := by positivity
  have hpow : ((L^3:ℕ):ℝ) / ((L^2:ℕ):ℝ) = (L:ℝ) := by push_cast; field_simp
  rw [hpow]
  apply le_of_mul_le_mul_right _ hc
  have hx := (div_le_iff₀ (by positivity)).mp hl
  rw [Nat.cast_pow] at hn
  calc
    _ = (L:ℝ)^2*(E*c) := by unfold E; ring
    _ ≤ (L:ℝ)^2*(L*δ^2) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = δ^2*(L:ℝ)^3 := by ring
    _ ≤ δ^2*(c*n) := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
    _ = _ := by ring

end Mott.Marked
