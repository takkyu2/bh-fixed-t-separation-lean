module

public import Sweep.ParallelCharge

/-! # One section test combining many disjoint time strips -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Road
set_option synthInstance.maxSize 512

open Probe BoxGrid Chime Atlas Passage

variable {α ι : Type} [Fintype α] [Fintype ι]
  {L H g c z n k : ℕ} [NeZero L] {ℓ : Layout H} {i : Axis}
  {x y s t : Site L} {Q : Finset α → Site L → ℕ} {J C K : ℝ}
  {T A : Finset α} {u : ℕ → Site L}
variable {E : Site L → Site L → Finset α → ι → ℝ} {b : Site L → ι → ℝ}
  {W : ι → ℝ} {U : Site L → ℝ}



variable [DecidableEq ι] {D : Switches ι α} {d : α → ℝ} {p : ℕ} [NeZero p] {e : Fin p ↪ α}
  {a : Fin p} {δ t₀ : ℝ} {β : Type} [Fintype β]
  {F : β → Site L → Site L → Finset α → ι → ℝ} {r : β → Site L → ι → ℝ}
  {Z : β → Finset α → Site L → ℕ}

theorem parallel_gain (h : Climb ℓ g c z L) (i : Axis) (group : ι → β)
    (hsup : ∀ l s t A j, group j ≠ l → F l s t A j = 0)
    (hq : ∀ l, Rates (Z l) C)
    (hc : 0 < C) (hk : 0 ≤ K) (hq' : ∀ l A s, Z l A s ≤ 1)
    (he : ∀ l s t, separation s t ≤ 1 → ∀ A j, |F l s t A j| ≤ r l s j)
    (hn : ∀ l s j, 0 ≤ r l s j)
    (hrow : ∀ l s, ∑ j, r l s j ≤ C) (hcol : ∀ l j, ∑ s, r l s j ≤ C)
    (hvar : ∀ l s t, separation s t ≤ 1 → Changes (F l s t) C)
    (hD : D.Built) (e : Fin p ↪ α) (d : α → ℝ) (P : β → Toss ι → Prop)
    (hδ : 0 < δ) (ht : 0 ≤ t₀)
    (hr : ∀ l y k, ∃ U, Reads (Z l) (F l) (loop (D.run y) (e k)) i
      (voltageGap D d (e k) (loop (D.run y) (e k))) U)
    (hs : ∀ l y, P l y → 6*δ ≤ netCharge (uniformPin e) (loop (D.run y) (e a)) ∧
      duty ℓ i (Z l) K (loop (D.run y) (e a)) = 1) :
    (2*t₀*(6*δ*yieldArea ℓ))*(∑ l, (fair ι).law.event (P l)) -
      t₀^2 * (overhead H δ C K * (L:ℝ)^3 * Fintype.card β) ≤
    (fair ι).law.eval (fun y => Recorder.through Recorder.squares (Recorder.sizeCut p δ)
      e d (D.run y)) := by
  let R := fun l => fieldFor ℓ i (Z l) K (F l)
  obtain ⟨⟨b',h₁,h₂,h₃⟩,h₄⟩ := parallel_charge (R := R) group
    (fun l => field_supported _ _ (hsup l))
    (fun l => field_charge h i (hq l) hc.le hk (hq' l) (he l) (hn l) (hrow l) (hcol l) (hvar l))
  have hc' := congestion_pos ℓ.width hc
  have hd : 0 ≤ deviation H C K := mul_nonneg zero_le_two (travel_nn _ hc.le hk)
  have h₀ : 0 ≤ yieldArea ℓ := by unfold yieldArea; positivity
  rw [overhead,← price_mul,← price_mul]
  refine le_trans (sub_le_sub ?_ le_rfl) (section_moment D _ e d t₀ hD hc'.le
    (by positivity) (by positivity) h₁ h₂ h₃ h₄ hδ)
  rw [mul_assoc (2*t₀)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [pairing_parallel]
  rw [Weighted.eval_sum _ univ (fun l y =>
    pairing D (Probe.carry (R l) (withMass δ (uniformPin e))) (uniformPin e) d (D.run y)),mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [Weighted.event_flag,← Weighted.eval_mul]
  apply Weighted.eval_mono
  intro y _
  refine support_paid D (R l) e d a (fun A => duty ℓ i (Z l) K A * yieldArea ℓ)
    _ hδ ?_ (fun _ => mul_nonneg (ramp_pos _ _) h₀) h₀ ?_
  · intro j
    obtain ⟨U,hu⟩ := hr l y j
    exact energy_work h hk hu
  exact fun hy => ⟨(hs l y hy).1,by rw [(hs l y hy).2,one_mul]⟩

end Mott.Wind.Road

