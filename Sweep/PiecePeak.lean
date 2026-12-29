module

public import Sweep.PiecePrice

/-! # Canonical exponential moment of the largest component load, uniform in the time mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Short
set_option synthInstance.maxSize 512


variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}
  [NeZero K]

def peakCap (L m : ℕ) (C : ℝ) := Real.exp 1 * (1 + C * (Real.exp 1 * volume L m))

theorem peak_mean {C : ℝ} (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hp : p ≤ K) (H : Thin L r w h) (hb : boosted r ≤ strength) (hh : |h| ≤ 1/8) (hc : 0 ≤ C)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      C * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0) :
    (P.histories K).eval (fun z => Real.exp ((peak (cubicGraph L) z:ℝ)/10)) ≤ peakCap L m C := by
  refine le_trans ((P.histories K).eval_mono fun z _ => peak_upper _ z) ?_
  rw [peakCap,Weighted.eval_mul,Weighted.eval_add,Weighted.const_eval _ (P.histories_total hp)]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le
  rw [MeshLaw.histories,Weighted.unit_eval,div_le_iff₀ (P.histories_pos hp),
    history_eval P (fun A => ∑ z ∈ A, peakWeight z), P.histories_sector,
    sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag,mul_right_comm]
  refine le_trans ((particles L K n m).sum_fixed (C := C) excess H.nonneg ?_ (f := peakWeight)
    (fun _ => (Real.exp_pos _).le)) ?_
  · intro q
    have e := hq q
    rw [sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag,
      sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag] at e
    exact e
  exact mul_le_mul_of_nonneg_left (tag_price H hb hh)
    (mul_nonneg hc ((particles L K _ _).coeff_nonneg H.nonneg excess _ 0))

private theorem law_unique {Ω : Type} {A B : Weighted Ω}
    (hd : A.dom = B.dom) (hw : A.w = B.w) : A = B := by
  cases A; cases B
  simp only at hd hw
  subst_vars; rfl

omit [NeZero K] in
theorem peak_transfer (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hr : 0 ≤ r) (hw : 0 ≤ w) :
    Wind.Full.bondLaw L K n m hr hw = P.histories K := by
  have he : (canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) : Film (Site L) K n m → ℝ) =
      canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) := by
    funext z
    unfold canonW
    split
    · rename_i hz
      have hh : excess z = 0 := (excess_zero z).mpr (hz.trans P.filling)
      rw [closed_shift _ h 0,hh,Int.cast_zero,mul_zero,Real.exp_zero,mul_one]
    exact rfl
  unfold Wind.Full.bondLaw MeshLaw.histories
  apply congrArg Weighted.unit
  refine law_unique ?_ he
  exact congrArg (fun f : Film (Site L) K n m → ℝ => univ.filter (fun z => f z ≠ 0)) he

end Mott.Short
