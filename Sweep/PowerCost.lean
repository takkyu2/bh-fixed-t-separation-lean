module

public import Sweep.SingleHit

/-! # Polynomial fourth moment for the total number of jumps, independent of the mesh size -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


open Wind
variable [NeZero K]

def volume (L m : ℕ) : ℝ := ((m+1:ℕ):ℝ) * ((L^3:ℕ):ℝ)

theorem volume_card (L m : ℕ) :
    ((univ : Finset (Cell (Site L) m)).card:ℝ) = volume L m := by
  simp only [card_univ,Cell,Fintype.card_prod,Fintype.card_fin,site_card,Nat.cast_mul,volume]

def roll (z : Film S K n m) := Real.exp (((moving z).card:ℝ) / 10)

theorem roll_bound (H : Thin L r w h) (hb : boosted r ≤ strength) :
    ∑ z ∈ (particles L K n m).objects univ, localRate r w h z * roll z ≤ volume L m := by
  have H' : Thin L (boosted r) w h :=
    {H with small := hb,positive := mul_nonneg (Real.exp_pos _).le H.positive}
  have hh : Thin L strength w h := {H with positive := strength_pos.le,small := le_rfl}
  rw [← volume_card]
  refine le_trans (sum_le_sum fun z _ => ?_) ((particles L K n m).light_total cylinder_card
    hh.nonneg H.light univ)
  have he : localRate r w h z * roll z = localRate (boosted r) w h z := by
    unfold localRate roll boosted
    rw [film_scale (by linarith [H.large] : 2 ≤ L),← Real.exp_nat_mul,mul_comm]
    ring_nf
  rw [he]
  simpa only [pow_zero,one_mul] using H'.scale z (Nat.zero_le _)

def powerCost (z : Film (Site L) K n m) :=
  240000 * (volume L m)^4 * ∑ u ∈ pieces (cubicGraph L) z, roll u

theorem powerCost_pos (z : Film (Site L) K n m) : 0 ≤ powerCost z :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem powerCost_mean (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hp : p ≤ K) (H : Thin L r w h) (hb : boosted r ≤ strength)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      Catalogue.comparison * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0) :
    (P.histories K).eval powerCost ≤ 240000 * (volume L m)^5 * Catalogue.comparison := by
  unfold powerCost
  rw [Weighted.eval_mul,show 240000 * (volume L m)^5 * Catalogue.comparison =
    240000 * volume L m ^4 * (Catalogue.comparison * volume L m) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [MeshLaw.histories,Weighted.unit_eval,div_le_iff₀ (P.histories_pos hp),
    history_eval P (fun A => ∑ z ∈ A, roll z), P.histories_sector,
    sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag,mul_right_comm]
  refine le_trans ((particles L K n m).sum_fixed (C := Catalogue.comparison) excess H.nonneg ?_ (f := roll)
    (fun _ => (Real.exp_pos _).le)) ?_
  · intro q
    have e := hq q
    rw [sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag,
      sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag] at e
    exact e
  exact mul_le_mul_of_nonneg_left (roll_bound H hb)
    (mul_nonneg Catalogue.comparison_pos.le ((particles L K _ _).coeff_nonneg H.nonneg excess _ 0))

set_option maxHeartbeats 700000 in
theorem work_four {z : Film (Site L) K n m}
    (hz : pieces (cubicGraph L) z ∈ (particles L K n m).bags univ) (x : Site L) :
    workload (cubicGraph L) z x ^4 ≤ powerCost z := by
  let A := pieces (cubicGraph L) z
  have hc : (A.card:ℝ) ≤ volume L m := by
    rw [← volume_card]
    exact Nat.cast_le.mpr ((particles L K n m).bag_size hz)
  have hv : 0 ≤ volume L m := (Nat.cast_nonneg _).trans hc
  have hh : workload (cubicGraph L) z x ≤ ∑ u ∈ A, ((moving u).card:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (fun _ hu => component_sub hu) fun _ _ _ => Nat.cast_nonneg _
  refine le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) hh 4) ?_
  rcases A.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty,zero_pow (by decide : 4 ≠ 0)]
    exact powerCost_pos _
  obtain ⟨a,ha,hm⟩ := exists_max_image A (fun u => ((moving u).card:ℝ)) h
  have he := Real.pow_div_factorial_le_exp (((moving a).card:ℝ)/10) (by positivity) 4
  norm_num [Nat.factorial] at he
  calc
    _ ≤ (volume L m * ((moving a).card:ℝ))^4 := by
      refine pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
        ((sum_le_sum (g := fun _ => ((moving a).card:ℝ)) hm).trans ?_) _
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ ≤ 240000 * volume L m ^4 * roll a := by
      rw [mul_pow,mul_right_comm (240000:ℝ),mul_comm]
      exact mul_le_mul_of_nonneg_right (by unfold roll; linarith only [he]) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (s := A) (f := roll)
      (fun u _ => (Real.exp_pos _).le) ha) (by positivity)

end Mott.Short
