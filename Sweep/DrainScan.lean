module

public import Sweep.DrainDual

/-! # Averaging the fixed-pin estimate over the low frequencies -/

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


def drainRate (Q : ℕ) (R : ℝ) := 324 * (Q:ℝ)^3 * 32008 / R

omit [NeZero L] [Fintype α] in
theorem axis_size (q : α → ℝ) (hq : ∀ z, |q z| ≤ 1) (s : α → Site L) (C : Finset α) :
    Sweep.Chain.budget (place s C) (fun x => q x) ≤ #C + normCost (place s C) (datum C q) := by
  refine add_le_add ?_ le_rfl
  have ht := sum_le_sum (s := univ) fun x : C => fun _ : x ∈ univ =>
    pow_le_pow_left₀ (abs_nonneg _) (hq x) 2
  simpa only [Complex.norm_real,Real.norm_eq_abs,one_pow,sum_const,nsmul_eq_mul,mul_one,
    card_univ,Fintype.card_coe] using ht

theorem drain_axis (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hi : Isolated D B C c) {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q)
    (hR : 0 < R)
    (hl : R ≤ L) (q : α → ℝ) :
    ((L^3:ℕ):ℝ)⁻¹ * (∑ k ∈ low L R, Sweep.Current.green k * ∑ e,
      energy D B P (drain (modeR s q k e) C)) ≤
      drainRate Q R * Sweep.Chain.budget (place s C) (fun x => q x) := by
  let u := fun x : C => (q x : ℂ)
  let F := fun k => Sweep.Chain.budget (place s C) (waveCharge (place s C) u k)
  have he (k) :
      (∑ e, energy D B P (drain (modeR s q k e) C)) ≤
        324 * (Q:ℝ)^3 * F k := by
    have ht (e) := drain_energy D hb hc hi hg (q := modeR s q k e)
      (waveCharge (place s C) u k) e (fun _ => rfl)
    rw [Fintype.sum_bool]
    unfold F
    linarith only [ht true,ht false]
  have hm := sum_le_sum (s := low L R) fun k _ =>
    mul_le_mul_of_nonneg_left (he k) (green_pos k).le
  simp_rw [mul_left_comm (Sweep.Current.green _) (324 * (Q:ℝ)^3),← mul_sum] at hm
  have hw := hm.trans (mul_le_mul_of_nonneg_left (wave_budget (place s C) u hR hl)
    (by positivity))
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ ((L^3:ℕ):ℝ)⁻¹)).trans_eq ?_
  have hv : 0 < ((L^3:ℕ):ℝ) := by have := NeZero.pos L; positivity
  unfold drainRate u
  field_simp


theorem drain_sum (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hi : Isolated D B C c) {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q)
    (hR : 0 < R) (hl : R ≤ L) (hq : ∀ i z, |q₃ i z| ≤ 1) :
    tested R s q₃ (fun q => energy D B P (drain q C)) ≤
      drainRate Q R * (3 * #C + chargeMass s q₃ C) := by
  have he := sum_le_sum (s := univ) fun i _ =>
    (drain_axis D hb hc hi hg hR hl (q₃ i)).trans
      (mul_le_mul_of_nonneg_left (axis_size _ (hq i) s C) (by unfold drainRate; positivity))
  rw [← mul_sum _ _ (drainRate Q R),sum_add_distrib,sum_const,card_univ,
    show Fintype.card Axis = 3 from Fintype.card_fin 3,nsmul_eq_mul,Nat.cast_ofNat] at he
  exact he

theorem drain_one (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hi : Isolated D B C c) {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q)
    (hq : ∀ i z, |q₃ i z| ≤ 1) (j : Axis) :
    energy D B P (drain (q₃ j) C) ≤
      162 * (Q:ℝ)^3 * (#C + chargeMass s q₃ C) := by
  have ht := drain_energy D hb hc hi hg (q := q₃ j) (fun x => q₃ j x) true (fun _ => rfl)
  refine ht.trans (mul_le_mul_of_nonneg_left ((axis_size _ (hq j) s C).trans
    (add_le_add le_rfl ?_)) (by positivity))
  exact single_le_sum (f := fun i => normCost (place s C) (datum C (q₃ i)))
    (fun i _ => norm_nonnegative _) (mem_univ j)

end Mott.Wind.Resolvent
