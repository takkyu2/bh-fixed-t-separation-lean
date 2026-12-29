module

public import Sweep.PatchRadius
public import Sweep.TiltInverse

/-! # Uniform comparison of the centered chemical potentials of two tori at one time mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {L P R K n m : ℕ} {x y : Site L} {a b : Site P} {r : ℝ}

variable [NeZero K] [NeZero L] {t h h' : ℝ}

def sampleCharge (K n m R : ℕ) [NeZero K] (r t h : ℝ) (j : Fin (m+1)) :=
  let F := catalog (cubicGraph (width R)) K n m
  F.localMean (closedW (cubicRates (width R) r) h t) (sheet m (core (width R)))
    (F.atCell excess (j,origin R))

def rootCharge (K n m R : ℕ) [NeZero K] (r t h : ℝ) :=
  ∑ j, sampleCharge K n m R r t h j

theorem charge_at (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hh : |h| ≤ 1/8) (hL : width R ≤ L) (j : Fin (m+1)) (x : Site L) :
    let F := catalog (cubicGraph L) K n m
    |F.localMean (closedW (cubicRates L r) h t) univ (F.atCell excess (j,x)) -
      sampleCharge K n m R r t h j| ≤ Real.exp (-(R:ℝ)) := by
  have ht := H.cell_bound hh (radial x) (fun _ => Nat.cast_nonneg _)
    (cover_cells hL x) (x := (j,x)) (by simp [radius])
  have he := (same_cube (centred hL x) r).local_charge K n m h t j (origin R)
  rw [centred_origin] at he
  dsimp only at ht
  rw [he] at ht
  exact ht

theorem charge_error (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hh : |h| ≤ 1/8) (hL : width R ≤ L) :
    |chargeMean (cubicGraph L) K n m (cubicRates L r) t h -
      Fintype.card (Site L) * rootCharge K n m R r t h| ≤
      Fintype.card (Site L) * (((m+1:ℕ):ℝ) * Real.exp (-(R:ℝ))) := by
  let F := catalog (cubicGraph L) K n m
  have hh' : Fintype.card (Site L) * rootCharge K n m R r t h =
      ∑ c : Cell (Site L) m, sampleCharge K n m R r t h c.1 := by
    simp only [Cell,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,rootCharge,mul_sum]
  rw [chargeMean,← F.cell_sum,hh',← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ =>
    charge_at H hh hL c.1 c.2).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

theorem potential_gap [NeZero P] (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (H' : Dilute (cubicGraph P) K n m (cubicRates P r) t)
    (hL : width R ≤ L) (hP : width R ≤ P)
    (hh : |h| ≤ 1/8) (hh' : |h'| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (hz' : chargeMean (cubicGraph P) K n m (cubicRates P r) t h' = 0) :
    |h-h'| ≤ 2 * ((m+1:ℕ):ℝ) / compression m (elapsed n m t) * Real.exp (-(R:ℝ)) := by
  have hp : 0 < (Fintype.card (Site P):ℝ) := by positivity
  have hl : 0 < (Fintype.card (Site L):ℝ) := by positivity
  have ha := charge_error H' hh' hP
  rw [hz',zero_sub,abs_neg,abs_mul,abs_of_pos hp] at ha
  have hb := (mul_le_mul_iff_right₀ hp).mp ha
  have hc := (abs_sub_le (chargeMean (cubicGraph L) K n m (cubicRates L r) t h')
    (Fintype.card (Site L) * rootCharge K n m R r t h') 0).trans
      (add_le_add (charge_error H hh' hL) (by
        rw [sub_zero,abs_mul,abs_of_pos hl]))
  have hd := H.mean_inverse hh' hh
  rw [hz,abs_sub_comm h' h] at hd
  rw [div_mul_eq_mul_div,le_div_iff₀ (compression_pos _ _)]
  apply le_of_mul_le_mul_left _ hl
  linarith only [hd.trans hc,mul_le_mul_of_nonneg_left hb hl.le]

end Mott.Patch

