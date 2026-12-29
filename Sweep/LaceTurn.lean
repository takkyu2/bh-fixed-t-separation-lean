module

public import Sweep.LaceScore

/-! # Summing reversible switches at two prescribed marks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks

variable {q l : α → ℝ} {d n : ℕ} {δ e : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {c : Toss ι} {Λ : ℝ}
variable {u : Fin d → P} {F : Perm α → ℝ}


def tilt (l q : α → ℝ) (u : Fin d → P) (a b : α) (F : Perm α → ℝ) (c : Toss ι) :=
  score l q u a b (D.run c) * F (D.run c)

theorem turn_cost (hD : D.Built) (hΛ : 0 < Λ) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y)
    (ha : a ∈ P) (hb : b ∈ P) (hF : Reverses P x y F)
    (he : 0 < e) (he' : e ≤ 1) (hl : ∀ i, 0 ≤ l i) (hd : 0 ≤ δ) (hl' : ∀ i, l i ≤ δ)
    (u : Fin d → P) (q : α → ℝ) (n : ℕ) (U : Finset α) (z : α) (c : Toss ι) :
    let H := upper (D.run c) u l n δ
    let J := lower (D.run c) u l n δ
    |halfTurn D P U n Λ x y z (tilt D l q u a b F) c| ≤
      conductance D P U n Λ x y z c * ((H-J+H*e)*arcCost (D.run c) P q a b) +
      H*(6*e⁻¹*strengthCap α n Λ) *
        (flag (encounter D P n x y z c)*signalCost D (D.run c) P q z) := by
  intro H J
  have hp := conductance_pos D hΛ P U n x y z c
  rw [halfTurn,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_self (abs_nonneg _) one_le_two).trans ?_
  rw [abs_mul,abs_of_nonneg hp]
  by_cases hh : encounter D P n x y z c
  swap; · simp [conductance,hh,flag]
  have hi := score_shift hx hy hne ha hb hF he he' hl hd hl' (encounter_flip D hD hx hy hne hh)
    hh.1 hh.2 u q
  unfold tilt
  refine (mul_le_mul_of_nonneg_left hi hp).trans ?_
  rw [mul_add]
  have hm := upper_nn hl hd (D.run c) n u
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    (conductance_le D hΛ P U n x y z c) (by positivity)).trans_eq ?_)
  unfold signalCost H
  ring

theorem turn_all (hD : D.Built) (hΛ : 0 < Λ) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y)
    (ha : a ∈ P) (hb : b ∈ P) (hF : Reverses P x y F)
    (he : 0 < e) (he' : e ≤ 1) (hl : ∀ i, 0 ≤ l i) (hd : 0 ≤ δ) (hl' : ∀ i, l i ≤ δ)
    (u : Fin d → P) (q : α → ℝ) (n : ℕ) (U : Finset α) (c : Toss ι) :
    let H := upper (D.run c) u l n δ
    let J := lower (D.run c) u l n δ
    (∑ z, |halfTurn D P U n Λ x y z (tilt D l q u a b F) c|) ≤
      intensity D P U n Λ x y c * ((H-J+H*e)*arcCost (D.run c) P q a b) +
      H*(6*e⁻¹*strengthCap α n Λ)*signalTotal D P q n c := by
  intro H J
  refine (sum_le_sum fun z _ =>
    turn_cost D hD hΛ hx hy hne ha hb hF he he' hl hd hl' u q n U z c).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  have hm : 0 ≤ H := upper_nn hl hd _ _ _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (joint_le D hx hy hne q n c)
    (by unfold strengthCap; positivity))

theorem combine {H J w r C B S : ℝ} (hr : 0 ≤ r) (hw : w ≤ 1+r) (hc : 0 ≤ C)
    (hj : 0 ≤ J) (hh : J ≤ H) (he : 0 < e) (he' : e ≤ 1) :
    (H*(r+2*e)+2*(H-J))*C + H*B + (w*((H-J+H*e)*C)+H*S) ≤
      H*(3*(r+e)*C + B + S) + 3*(H-J)*C := by
  have h₁ := sub_nonneg.mpr hh
  have h₂ := hj.trans hh
  have h₃ := mul_le_mul_of_nonneg_right hw (show 0 ≤ (H-J+H*e)*C by positivity)
  have h₄ := mul_le_of_le_one_right h₂ he'
  have h₅ : r * ((H-J+H*e)*C) ≤ r * ((2*H)*C) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [h₄,hj]) hc) hr
  linarith only [h₃,h₅]

end Mott.Wind.Resolvent.Lace
