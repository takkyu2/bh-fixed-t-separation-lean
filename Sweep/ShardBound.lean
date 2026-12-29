module

public import Sweep.ShardIterate

/-! # Control of the diagonal cost by off-diagonal pairs across scales -/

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


open Spray TestSet
variable (S : Spray α) (G : TestSet α) {r η : ℝ} {k J n : ℕ}


def diagPrice (α : Type) [Fintype α] (J k : ℕ) (C : ℝ) :=
  9*(markLoss J k*(Fintype.card α * (48019:ℝ))^2 + thinError α k + J*(C + thinError α k))

theorem diagonal_control (hg : G.cap) (hJ : 1 ≤ J) (hη : 0 < η) (hu : η ≤ 1/2)
    (hN : 1 ≤ (2:ℝ)^J*η) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ r, η ≤ r → ∀ (hp : 0 < r) (ht : r ≤ 1/2), let S := uniformPins α hp ht
      markLoss J k*billCross D S G ≤ C + 1/(J:ℝ)*billDiag D S G) :
    billDiag D (uniformPins α hη hu) G ≤ diagPrice α J k C := by
  let u := fun r : ℝ => if h : 0 < r ∧ r ≤ 1/2 then billDiag D (uniformPins α h.1 h.2) G else 0
  have he (r : ℝ) (hp : 0 < r) (hr : r ≤ 1/2) : u r = billDiag D (uniformPins α hp hr) G :=
    by simp only [u,dite_eq_left (show 0 < r ∧ r ≤ 1/2 from ⟨hp,hr⟩)]
  have h₀ := thinError_pos (α := α) k
  have ht := markLoss_ge (show (1:ℝ) ≤ J by exact_mod_cast hJ) k
  rw [← he]
  unfold diagPrice
  refine dyadic_loss hJ hη hu hN (by positivity) (by positivity) ?_ ?_
  · intro r hr hs hp
    rw [he r (hη.trans_le hr) hs]
    exact bill_top D _ G hg (fun _ => rfl) hp hs hJ k
  intro r hr hs
  have hp := hη.trans_le hr
  have h₂ : 2*r ≤ 1/2 := by linarith
  have hl : η ≤ 2*r := by linarith
  rw [he r hp (by linarith),he (2*r) (hη.trans_le hl) h₂]
  have hv := h (2*r) hl (hη.trans_le hl) h₂
  refine (bill_twice D _ G hg (fun _ => rfl) hp h₂ hJ k).trans ?_
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

theorem cross_control {C p : ℝ} (hJ : 1 ≤ J) (_hC : 0 ≤ C)
    (hp : 0 ≤ p) (ht : p*(J:ℝ)*markLoss J k ≤ 1/2)
    (hc : billCross D S G ≤ C + p*billPower D S G) :
    markLoss J k*billCross D S G ≤ 2*markLoss J k*C + 1/(J:ℝ)*billDiag D S G := by
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hj' : (0:ℝ) < J := by linarith
  have hl := markLoss_ge hj k
  have hu : 0 ≤ markLoss J k := by linarith
  have hm : p*markLoss J k ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp hj) hu).trans ht
  have hx := mul_le_mul_of_nonneg_left
    (hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (power_bill D S G) hp))) hu
  have hd : p*markLoss J k ≤ 1/(J:ℝ)/2 := by
    rw [div_right_comm]
    exact (le_div_iff₀ hj').mpr (by linarith only [ht])
  linarith only [hx,mul_le_mul_of_nonneg_right hd (billDiag_nn D S G),
    mul_le_mul_of_nonneg_right (show p ≤ 1/2 by nlinarith) (mul_nonneg hu (billCross_nn D S G))]

end Mott.Wind.Resolvent
