module

public import Sweep.KnotSplit

/-! # Absolute energy cost on an exceptional sample -/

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


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)


variable (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)


include hs hb hc hr hp hu

theorem bad_energy (hq : ∀ z, |q z| ≤ 1) (hv : 1/r ≤ Fintype.card α) :
    |kernelEnergy D S B q| ≤ 5*(Fintype.card α:ℝ)^4 := by
  have hh : (#B:ℝ) ≤ Fintype.card α := Nat.cast_le.mpr (card_le_univ _)
  have h₁ : 1 ≤ (Fintype.card α:ℝ) :=
    (one_le_div hp |>.mpr (by linarith)).trans hv
  have h₂ : (Fintype.card α:ℝ)^2 ≤ (Fintype.card α:ℝ)^4 :=
    pow_le_pow_right₀ h₁ (by decide)
  have h₃ := hh.trans ((le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans h₂)
  refine abs_le.mpr ⟨le_trans (neg_le_neg (h₃.trans (le_mul_of_one_le_left
    (by positivity) (by norm_num)))) (energy_floor D S hs hb hc hr hp hu hq),?_⟩
  refine (energy_worst D S hs hb hc hr hp (by linarith) hq).trans ?_
  have hn : 2*(1/r+1)+1 ≤ 5*(Fintype.card α:ℝ) := by linarith only [h₁,hv]
  exact (mul_le_mul hh hn (by positivity) (by positivity)).trans
    ((show (Fintype.card α:ℝ)*(5*Fintype.card α) = 5*(Fintype.card α:ℝ)^2 by ring).trans_le
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)))

end Mott.Wind.Resolvent
