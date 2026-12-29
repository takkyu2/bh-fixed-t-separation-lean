module

public import Sweep.CrossRisk

/-! # Closing the fourth moment inequalities with one schedule risk -/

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


theorem charge_scale (hk : 0 < κ) (hn : 1 ≤ n) (ht : 380*κ*n*markLoss n k ≤ 1) :
    14*κ ≤ 1/2 ∧ 380*κ ≤ 1 ∧ 0 ≤ markLoss n k ∧ markLoss n k*(380*κ) ≤ 1/(n:ℝ) := by
  have hj : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (0:ℝ) < n := by linarith
  have hh := markLoss_ge hj k
  have hv := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le
    hj (le_trans (by norm_num : (1:ℝ) ≤ 2) hh)) hk.le
  exact ⟨by linarith,by linarith,by linarith,(le_div_iff₀ hj').mpr (by linarith only [ht])⟩

def fourthPrice (α : Type) [Fintype α] (n k : ℕ) (A C : ℝ) :=
  8*A + C + 47 * diagPrice α n k (markLoss n k*C)

theorem combined_bound (G : TestSet α) (hg : G.cap)
    (hη : 0 < η) (hu : η ≤ 1/2) (hn : 1 ≤ n) (hN : 1 ≤ (2:ℝ)^n*η)
    {A C : ℝ} (hC : 0 ≤ C) (hk : 0 < κ) (ht : 380*κ*n*markLoss n k ≤ 1)
    (hX : retainedFourth D (uniformPins α hη hu) G ≤ 8*A +
      44*removedFourth D (uniformPins α hη hu) G)
    (hZ : ∀ r, η ≤ r → ∀ (hp : 0 < r) (hw : r ≤ 1/2), let S := uniformPins α hp hw
      billCross D S G ≤ C + (380*κ)*billDiag D S G) :
    let S := uniformPins α hη hu
    retainedFourth D S G + billPower D S G + billDiag D S G ≤ fourthPrice α n k A C := by
  intro S
  obtain ⟨_,hh,hl,hs⟩ := charge_scale hk hn ht
  have hd : billDiag D S G ≤ diagPrice α n k (markLoss n k*C) := by
    refine diagonal_control D G hg hn hη hu hN (mul_nonneg hl hC) ?_
    intro r hr hp hw T
    apply (mul_le_mul_of_nonneg_left (hZ r hr hp hw) hl).trans
    rw [mul_add,← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (billDiag_nn D T G))
  have hc : billCross D S G ≤ C + billDiag D S G :=
    (hZ η le_rfl hη hu).trans (add_le_add le_rfl
      (mul_le_of_le_one_left (billDiag_nn D S G) hh))
  change retainedFourth D S G ≤ 8*A + 44*removedFourth D S G at hX
  unfold fourthPrice
  linarith only [hX,removed_bill D S G,hc,power_bill D S G,hd]

def fourthBase (α : Type) [Fintype α] (L Q J m t : ℕ) (R δ f X η Λ : ℝ) :=
  quartFee Q J m t L R δ f X ^ 2 + (350000 * worst η (univ : Finset α))^2 * Λ

def fourthCross (α : Type) [Fintype α] (L Q m : ℕ) (R κ A Λ : ℝ) :=
  coarsePrice α L Q m R κ A (gross α ^ 2 * Λ)

theorem fourthCross_nn {A Λ : ℝ} (ha : 0 ≤ A) (he : 0 ≤ Λ) (hk : 0 < κ) (L Q m : ℕ) (R : ℝ) :
    0 ≤ fourthCross α L Q m R κ A Λ := by
  unfold fourthCross coarsePrice straightCost; positivity

end Mott.Wind.Resolvent
