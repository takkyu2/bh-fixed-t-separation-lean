module

public import Sweep.PieceBurden

/-! # Exponential cost of the maximal spacetime component at fixed filling -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Short
set_option synthInstance.maxSize 512


variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}
  [NeZero K]

def loaded (m : ℕ) (w h : ℝ) := h + 1/(10 * (((m+1:ℕ):ℝ) * w))

theorem loaded_bound (m : ℕ) (hw : 512 ≤ w) (hh : |h| ≤ 1/8) :
    |loaded m w h| ≤ 3/8 := by
  have hb : 512 ≤ ((m+1:ℕ):ℝ) * w :=
    hw.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast Nat.succ_pos m))
  unfold loaded
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (by positivity : 0 < 1 / (10 * (((m+1:ℕ):ℝ) * w)))]
  have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10*512)
    (mul_le_mul_of_nonneg_left hb (by norm_num))
  linarith

theorem price_tag (H : Thin L r w h) (z : Film (Site L) K n m) :
    localRate r w h z * peakWeight z ≤ Real.exp 1 *
      (localRate (boosted r) w (loaded m w h) z * Real.exp (2 * (support z).card)) := by
  have hw : 0 < w := by linarith [H.lower]
  have he : ((m+1:ℕ):ℝ)*w*(loaded m w h - h) = 1/10 := by
    unfold loaded
    rw [add_sub_cancel_left]
    field_simp
  have : NeZero L := ⟨by linarith [H.large]⟩
  have hh : 0 ≤ excess z + ((support z).card:ℤ) + 1 := by
    have h' : (initial z 0:ℤ) ≤ 1 + excess z + (support z).card := by
      exact_mod_cast Tags.initial_le z 0
    omega
  have hp : (burden z:ℝ) = 1 + (excess z + ((support z).card:ℝ) + 1) + (moving z).card := by
    simp only [burden,Nat.cast_add,Nat.cast_one]
    rw [← Int.cast_natCast (R := ℝ) (n := (excess z + (support z).card + 1).toNat),
      Int.toNat_of_nonneg hh]
    push_cast; rfl
  have hu := H.nonneg z
  unfold localRate boosted at *
  rw [peakWeight,hp,closed_shift _ h (loaded m w h),elapsed_eq,he,
    film_scale (by linarith [H.large] : 2 ≤ L),← Real.exp_nat_mul,
    mul_comm (Real.exp 1) _,mul_comm (Real.exp _)
      (closedW (cubicRates L r) h _ z),mul_assoc,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hu
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) (support z).card]

theorem tag_price (H : Thin L r w h) (hb : boosted r ≤ strength) (hh : |h| ≤ 1/8) :
    ∑ z ∈ (particles L K n m).objects univ, localRate r w h z * peakWeight z ≤
      Real.exp 1 * volume L m := by
  let k := loaded m w h
  let F := particles L K n m
  have H' : Thin L (boosted r) w k :=
    {H with small := hb,positive := mul_nonneg (Real.exp_pos _).le H.positive, center := loaded_bound m H.lower hh}
  have H₀ : Thin L strength w k := {H' with positive := strength_pos.le,small := le_rfl}
  have hf : ∀ z, 0 ≤ F.reserve (localRate strength w k) z :=
    fun z => mul_nonneg (H₀.nonneg z) (Real.exp_pos _).le
  have ht := F.objects_sum hf (D := univ) (fun x => F.light_hits cylinder_card H'.light univ x)
  rw [volume_card] at ht
  have hv : 0 ≤ volume L m := by unfold volume; positivity
  refine le_trans (sum_le_sum fun z _ => price_tag H z) ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_trans (sum_le_sum fun z _ => ?_) (ht.trans (mul_le_of_le_one_right hv (by norm_num)))
  unfold Catalogue.reserve
  exact mul_le_mul_of_nonneg_right (show localRate (boosted r) w k z ≤ localRate strength w k z from
    by simpa only [pow_zero,one_mul] using H'.scale z (Nat.zero_le _)) (Real.exp_pos _).le

end Mott.Short
