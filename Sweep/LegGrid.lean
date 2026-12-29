module

public import Sweep.LegBench
public import Sweep.ContactGrid

/-! # Drift of observed segment densities with two physical legs held in the score -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open Tip Atlas BoxGrid Marked Marks
variable {L J k m n C : ℕ} [NeZero L] {h t r δ : ℝ}
variable {H l : ℕ} {ℓ : Layout H}
variable {P : Finset (Fin (L^3))} {x y : Fin (L^3)} {N G : Wiring (L^3) → ℝ}
variable (Y : MeshLaw (L^3) J (cubicRates L r) h t)


variable {A : Site L → Site L → ℝ}

theorem sensor_grid (hA : ∀ z w, |A z w| ≤ 1) (ht : Marks.Test P x y N G) (hl : l ≤ ℓ.d) (hz : ℓ.zoned L) (hL : 3 ≤ L)
    (hr : Room (Fintype.card (ℓ.Index l)) (L^3) J (6*ℓ.sideAt l) (ℓ.sideAt l ^ 3)
      k m t r 1 δ) (hk : k ≤ L^3) (n C : ℕ) :
    |(Y.draw (ℓ.Index l)).eval (fun z =>
      sensor A x y z.1 * (z.1.rankMass P x n C (ℓ.area L l z.2) * z.1.rankMass P y n C (ℓ.area L l z.2) * G z.1.2))| ≤
      (C:ℝ)^2 * (3*δ + 1/(ℓ.sideAt l:ℝ)^3) := by
  let v : ℓ.Offset l l := Classical.arbitrary _
  obtain ⟨R,hg,hx,hy⟩ := (hz.linked hL hl (le_refl l) r).2 v v (beside_self v)
  rw [inner_same] at hx hy
  let Q := Y.draw (ℓ.Index l)
  have hd : Q.eval (fun z => diagonal (ℓ.area L l z.2) (ℓ.area L l z.2)) ≤
      1/(ℓ.sideAt l:ℝ)^3 := Q.eval_upper (Y.draw_total _) fun z _ =>
    diagonal_bound (boxLaw_total _ _ _) (sparse_box hz (fun _ h => Layout.root_plot hl z.2 h))
  let F := fun (i j : Fin C) (z : Tip (Site L) (L^3) × ℓ.Index l) =>
    sensor A x y z.1 * z.1.meet P x y n i j G (ℓ.area L l z.2) (ℓ.area L l z.2)
  have he (i j : Fin C) : |Q.eval (F i j)| ≤ 6*δ + 2*(1/(ℓ.sideAt l:ℝ)^3) := by
    have ha := hg.sensor_contact hA Y ht hr hk n i j
    rw [hx,hy] at ha
    exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd zero_le_two))
  have hh : |Q.eval (fun z => ∑ i, ∑ j, F i j z)| ≤
      2*((C:ℝ)^2 * (3*δ + 1/(ℓ.sideAt l:ℝ)^3)) := by
    rw [Q.eval_sum univ (fun i z => ∑ j, F i j z)]
    simp_rw [Q.eval_sum univ (fun j z => F _ j z)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => he i j)).trans_eq ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [F,← mul_sum,all_ranks,mul_left_comm (sensor A x y _) (2:ℝ),Weighted.eval_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  exact le_of_mul_le_mul_left hh (by norm_num)

end Mott.Profile
