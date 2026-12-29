module

public import Sweep.SpaceLocal
public import Sweep.ChainRoute

/-! # Centering at a mean on a finite lattice ball -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {L R T : ℕ} [NeZero L] {a b c : Site L} {f : Site L → ℝ}

def smoothAt (R : ℕ) (f : Site L → ℝ) (x : Site L) :=
  (∑ y ∈ near x R, f y) / (#(near x R):ℝ)

omit [NeZero L] in
theorem sample_sq (R : ℕ) (f : Site L → ℝ) (x : Site L) (d : ℝ) :
    (#(near x R):ℝ) * (smoothAt R f x - d)^2 ≤ ∑ y ∈ near x R, (f y-d)^2 := by
  have hp : 0 < (#(near x R):ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,at_center x R⟩)
  have he : smoothAt R f x - d = (∑ y ∈ near x R, (f y-d)) / (#(near x R):ℝ) := by
    rw [smoothAt,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hp.ne']
  have hh := sum_mul_sq_le_sq_mul_sq (near x R) (fun _ => (1:ℝ)) (fun y => f y-d)
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,one_mul] at hh
  rw [he,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh hp.le).trans_eq (by ring)

omit [NeZero L] in
theorem difference_sq (R T : ℕ) (f : Site L → ℝ) (x : Site L) :
    (#(near x R):ℝ) * (#(near x T):ℝ) * (smoothAt R f x - smoothAt T f x)^2 ≤
      ∑ y ∈ near x R, osc (R+T) f y := by
  rw [mul_comm (#(near x R):ℝ),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (sample_sq R f x _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [sub_sq_comm]
  refine (sample_sq T f x (f y)).trans ?_
  have hs : near x T ⊆ near y (R+T) := by
    intro z hz
    have hu : separation y x = separation x y := sep_symm _ _
    exact in_near.mpr ((sep_triangle _ x _).trans
      (Nat.add_le_add (hu.trans_le (in_near.mp hy)) (in_near.mp hz)))
  simp_rw [sub_sq_comm _ (f y)]
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _

end Sweep.Chain
