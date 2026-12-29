module

public import Sweep.TicketMean
public import Sweep.WholeCrowd

/-! # Removing unobserved labels using the second moment of the full occupation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512


variable {L J p : ℕ} [NeZero L] {h t r : ℝ}

open Tip Atlas
variable {H C k : ℕ} [NeZero p] {ℓ : Layout H}

def fee (p C k : ℕ) := ((k:ℝ)/p + 1/(C:ℝ))

omit [NeZero L] in
theorem slot_loss (q : Tip (Site L) p) (s : Site L) (hc : 0 < C) (k : ℕ) :
    (∑ i ∈ seatsAt q.1 s, lengthFrac q.2 i) ≤
      (∑ i ∈ univ.filter (fun i => place q.1 i = s ∧ slotNo q.1 i < C),
        flag (Long k q.2 i) * lengthFrac q.2 i) +
        fee p C k * (number q.1 s:ℝ)^2 := by
  let n := number q.1 s
  have hm : (n:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (show n ≤ n^2 by nlinarith [Nat.le_mul_self n])
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hd : (0:ℝ) < C := by positivity
  by_cases hn : C ≤ n
  · have ht : (∑ i ∈ seatsAt q.1 s, lengthFrac q.2 i) ≤ (n:ℝ) :=
      (sum_le_sum fun i _ => (length_unit q.2 i).2).trans_eq (by simp [seats_count,n])
    refine ht.trans (le_add_of_nonneg_of_le (sum_nonneg fun i _ =>
      mul_nonneg (flag_nonneg _) (length_unit q.2 i).1) ?_)
    have he : (C:ℝ) ≤ n := Nat.cast_le.mpr hn
    have hw : (n:ℝ) ≤ (1/(C:ℝ)) * n^2 := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ hd,sq]
      gcongr
    exact hw.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
  have hu : univ.filter (fun i => place q.1 i = s ∧ slotNo q.1 i < C) = seatsAt q.1 s := by
    ext i
    simp only [seatsAt,mem_filter,mem_univ,true_and]
    refine ⟨And.left,fun hi => ⟨hi,?_⟩⟩
    have hv : slotNo q.1 i < number q.1 (place q.1 i) := ((frame q.1) i).2.isLt
    rw [hi] at hv
    exact hv.trans (lt_of_not_ge hn)
  rw [hu]
  have ht (i : Fin p) : lengthFrac q.2 i ≤ flag (Long k q.2 i) * lengthFrac q.2 i + k/(p:ℝ) := by
    by_cases h : Long k q.2 i
    · rw [flag_one h,one_mul]; exact le_add_of_nonneg_right (by positivity)
    rw [flag_zero h,zero_mul,zero_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt h)) hp.le
  refine (sum_le_sum (fun i _ => ht i)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,seats_count,mul_comm (number q.1 s:ℝ)]
  exact add_le_add_right (mul_le_mul (le_add_of_nonneg_right (by positivity)) hm
    (by positivity) (by positivity)) _

omit [NeZero p] in
theorem overlap_bound (P : MeshLaw (L^3) J (cubicRates L r) h t)
    (hz : ℓ.zoned L) (hc : 0 < C) (k : ℕ) {c : ℝ} (hp : ((L^3:ℕ):ℝ) ≤ c*ℓ.space) :
    P.law.eval (fun q => gramMass q.2) ≤
      P.law.eval (fun q => q.overlap C k (ℓ.whole L)) + fee (L^3) C k * (33*c) := by
  rw [← link_mean P (ℓ.whole_total L)]
  have hf : 0 ≤ fee (L^3) C k := by unfold fee; positivity
  have he (q : Tip (Site L) (L^3)) :
      (ℓ.whole L).eval (fun s => ∑ i ∈ seatsAt q.1 s, lengthFrac q.2 i) ≤
        q.overlap C k (ℓ.whole L) + fee (L^3) C k * ((∑ s, (number q.1 s:ℝ)^2)/ℓ.space) := by
    refine ((ℓ.whole L).eval_mono fun s _ => slot_loss q s hc k).trans ?_
    rw [Weighted.eval_add,Weighted.eval_mul,Tip.overlap,probe_eval]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (part_eval hz _ (fun _ => sq_nonneg _)) hf) _
  refine (P.law.eval_mono fun q _ => he q).trans ?_
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_div]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ((div_le_iff₀ ℓ.space_pos).mpr
    (P.square_load.trans (by linarith only [hp]))) hf) _

end Mott.Marked
