module

public import Sweep.CancelDamped

/-! # A quadratic estimate for one ordered pair under a bound on the intensity error -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}


theorem pair_error (hb : D.Built) (hΛ : 0 < Λ)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (ht : 0 < e) (hu : e ≤ 1) (hn : 0 < n)
    {w : ℝ} (hw : |intensity D P U n Λ x y c -
      reachShare (D.run c) P n x * reachShare (D.run c) P n y| ≤ w) (q : α → ℝ) :
    |pairRemainder D P U q n Λ x y c| ≤
      2*(w+e)*arcCost (D.run c) P q x y +
      e⁻¹*(earlyPower (D.run c) P n q x + earlyPower (D.run c) P n q y) +
      6*e⁻¹*strengthCap α n Λ * jointSignal D P q n x y c := by
  have ha := unweighted_error hx hy hn hw ht q
  have hd := damped_sum D hb hΛ hx hy hne ht hu U q n c
  have hv : 0 ≤ w := (abs_nonneg _).trans hw
  have hs : intensity D P U n Λ x y c * e ≤ w+e := by
    linarith only [mul_le_mul_of_nonneg_right (share_error_le hx hy hn hw).1 ht.le,
      mul_le_of_le_one_right hv hu]
  have hh : 0 ≤ arcCost (D.run c) P q x y := by unfold arcCost; positivity
  rw [pairRemainder]
  refine (abs_add_le _ _).trans ((add_le_add ha hd).trans ?_)
  rw [← mul_assoc (intensity D _ _ _ _ _ _ _) e]
  have he := mul_le_mul_of_nonneg_right hs hh
  unfold arcCost at he ⊢
  linarith only [he]

def pairLoss (α : Type) [Fintype α] (n : ℕ) (Λ : ℝ) := 1 + n*strengthCap α n Λ

omit [NeZero L] in
theorem intensity_all (hb : D.Built) (hQ : 1 ≤ Q) (hΛ : 0 < Λ) (hn : 0 < n)
    (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hd : 2*δ*Q ≤ (L:ℝ)^3)
    (hl : 2*Q*Λ ≤ (L:ℝ)^3) (hk : (k:ℝ)*Q ≤ ρ*(L:ℝ)^3)
    (h : P ⊆ U) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (c : Toss ι)
    (s : α → Site L) (m : ℕ) :
    |intensity D P U n Λ x y c - reachShare (D.run c) P n x * reachShare (D.run c) P n y| ≤
      intensityError α n k m Λ R ρ δ + pairLoss α n Λ * flag (¬roundSafe D s Q m k R δ c U) := by
  by_cases ha : roundSafe D s Q m k R δ c U
  · rw [flag_zero (not_not.mpr ha),mul_zero,add_zero]
    exact intensity_safe D hb hQ hΛ hn ha hR hρ hd hl hk h hx hy hne
  rw [flag_one ha,mul_one]
  obtain ⟨hp,hb'⟩ := intensity_bound D hb hΛ P U n x y c
  obtain ⟨hx₁,hx₂⟩ := share_unit (D.run c) P n x
  obtain ⟨hy₁,hy₂⟩ := share_unit (D.run c) P n y
  refine le_add_of_nonneg_of_le (by unfold intensityError strengthCap; positivity) ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hp,abs_of_nonneg (mul_nonneg hx₁ hy₁),pairLoss,add_comm]
  exact add_le_add (by simpa using mul_le_mul hx₂ hy₂ hy₁ zero_le_one) hb'

end Mott.Wind.Resolvent
