module

public import Sweep.ParcelCover

/-! # Uniform comparison to the true same-cycle mass with all box sizes allowed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)
variable {X Y Z : Point} {d c s : ℕ}
open scoped Fin.NatCast

open Tip

theorem dot_loss (s : ℕ) (X : Point) :
    2*(strength P s 0 -
      P.law.eval (fun q => dot q (boxLaw L s 0) (boxLaw L s X))) ≤ dist P s 0 X := by
  refine le_trans ?_ (P.law.eval_mono fun q _ => gap_cycle q (boxLaw L s 0) (boxLaw L s X))
  simp only [cycleGap_eq,Weighted.eval_sub,Weighted.eval_add,Weighted.eval_mul]
  have hh := strength_const P s X
  unfold strength at *
  linarith only [hh]

theorem from_grid (hs : 0 < s) (hc : 0 < c) (hl : s*c ≤ L) (hh : L ≤ s*(c+1))
    {w : ℝ} (hx : ∀ i : Site c, dist P s 0 (child c 0 i) ≤ w) :
    strength P s 0 ≤ P.law.eval (fun q => gramMass q.2) + 7/(c:ℝ) + w/2 := by
  let : NeZero c := ⟨hc.ne'⟩
  let : NeZero s := ⟨hs.ne'⟩
  have ht := (unif (Site c)).eval_upper (unif_total _) fun i _ => (dot_loss P s _).trans (hx i)
  simp only [Weighted.eval_mul,Weighted.eval_sub,Weighted.const_eval _ (unif_total _)] at ht
  rw [Weighted.eval_swap] at ht
  simp_rw [dot_mixture _ hs hc] at ht
  linarith only [ht,global_dot P hs hc hl hh (boxLaw_total L s 0)]

variable {H h : ℕ} {ℓ : Layout H}

theorem to_world {z : ℕ} (hz : 0 < z) (hs : ℓ.sideAt h * z ≤ L)
    (hh : h < ℓ.d) (hw : L ≤ 6*ℓ.b * ℓ.sideAt ℓ.d) :
    strength P (ℓ.sideAt h) 0 ≤ P.law.eval (fun q => gramMass q.2) + 7/(z:ℝ) +
      travelCost ℓ.b * P.law.eval (dispersion ℓ h)/2 := by
  let s := ℓ.sideAt h
  have hp : 0 < s := ℓ.side_pos _
  have he : z ≤ L/s := (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm _ _).le.trans hs)
  have ht : L ≤ s*(L/s+1) := by
    rw [Nat.mul_add,Nat.mul_one]; have := Nat.div_add_mod L s; have := Nat.mod_lt L hp; omega
  have hv (i : Site (L/s)) : ∀ j, child (L/s) 0 i j ≤ L/(ℓ.sideAt h) := by
    intro j
    simp [child,s]
  have hz' : (0:ℝ) < z := by positivity
  refine (from_grid P hp (hz.trans_le he) (Nat.mul_div_le L s) ht
    (fun i => on_grid P hh hw _ (hv i))).trans ?_
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hz' (Nat.cast_le.mpr he))) le_rfl

end Mott.Profile
