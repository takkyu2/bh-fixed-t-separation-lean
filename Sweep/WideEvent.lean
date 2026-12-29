module

public import Sweep.MacroSum

/-! # Loss from imposing cancellation on an event of nonzero individual winding -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d ρ q : ℝ}

def crosses (ρ q : ℝ) (i : Axis) (h : History L n) :=
  ∃ A ∈ cycles h.1, selected ρ q i h A

def wideHit (ρ q : ℝ) (i : Axis) (h : History L n) : ℝ :=
  if crosses ρ q i h then 1 else 0

def chance (v g ρ q : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, block v g (L := L) (fun _ => wideHit ρ q i) n

theorem chance_sum (hv : 0 ≤ v) (hg : 0 ≤ g) (ρ q : ℝ) (i : Axis) (L : ℕ) :
    HasSum (block v g (L := L) (fun _ => wideHit ρ q i)) (chance v g ρ q i L) := by
  refine (block_summable hv hg _ fun n h => ?_).hasSum
  unfold wideHit
  split
  · rw [abs_one]; exact one_le_pow₀ (by norm_num)
  rw [abs_zero]; positivity

theorem one_le_energy (hq : 0 < q) (hh : crosses ρ q i h) : 1 ≤ energy i h := by
  obtain ⟨A,hA,_,hw⟩ := hh
  refine le_trans ?_ (single_le_sum (f := fun A => (WC h.2.2 i A : ℝ)^2)
    (fun _ _ => sq_nonneg _) hA)
  have hx : 0 < (WC h.2.2 i A : ℝ)^2 := hq.trans_le hw
  have hz : (0:ℤ) < (WC h.2.2 i A)^2 := by exact_mod_cast hx
  have h₁ : (1:ℤ) ≤ (WC h.2.2 i A)^2 := hz
  exact_mod_cast h₁

theorem wideHit_le (hl : 0 < L) (hv : 0 < v) (hg : 0 ≤ g)
    (hh : mass v g h ≠ 0) (hq : 0 < q) (ρ : ℝ) (i : Axis) :
    wideHit ρ q i h ≤ largeEvent (price v g) ρ q i h + (W h.2.2 i : ℝ)^2 + debt v g h := by
  have hd := debt_nn v g h
  have hp : 0 ≤ largeEvent (price v g) ρ q i h := by unfold largeEvent; split <;> positivity
  unfold wideHit
  split
  · next hx =>
    by_cases hw : W h.2.2 i = 0
    · by_cases hc : ∀ A ∈ cycles h.1, (L:ℝ)*|(WC h.2.2 i A:ℝ)| ≤ price v g * A.card
      · have he : energy i h ≠ 0 := (zero_lt_one.trans_le (one_le_energy hq hx)).ne'
        have hb : balanced (price v g) i h := ⟨hw,hc,both_signs hw he⟩
        unfold largeEvent
        rw [ite_eq_left ⟨hb,hx⟩]
        exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right hd)
      push Not at hc
      obtain ⟨A,hA,ha⟩ := hc
      have hh' := excess_tag hl hv.le hg hh hA ha
      exact (hh'.1.trans hh'.2).trans (le_add_of_nonneg_left (by positivity))
    have hh' : 1 ≤ (W h.2.2 i:ℝ)^2 := by rw [← sq_abs]; exact one_le_pow₀ (one_turn hw)
    exact hh'.trans ((le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right hd))
  positivity

theorem chance_le (hl : 0 < L) (hv : 0 < v) (hg : 0 ≤ g) (hq : 0 < q)
    (ρ : ℝ) (i : Axis) :
    chance v g ρ q i L ≤ macroProb v g (price v g) ρ q i L + total v g i L + payment v g L := by
  refine hasSum_le (fun n => ?_) (chance_sum hv.le hg _ _ _ _)
    (((macroProb_sum hv.le hg _ _ _ _ _).add
      (gross_sum hv.le hg i L)).add (debt_hasSum v g L))
  simp only [block,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  rw [← mul_add,← mul_add]
  by_cases hh : mass v g h = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_left (wideHit_le hl hv hg hh hq ρ i) (mass_nonneg hv.le hg h)

end Kernel
end Sweep

