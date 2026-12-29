module

public import Sweep.ContactBench
public import Sweep.ParcelLocal

/-! # The contact drift factors into two observed segment densities -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S}
  {n a c : ℕ} {H δ r : ℝ} {D : Ticket S}


variable {P : Finset (Fin p)} {x y : Fin p} {N G : Wiring p → ℝ}
  {q : Tip S p} {u : Occ S p} {i j C k m : ℕ}
open Marks


namespace Tip

def rankMass (q : Tip S p) (P : Finset (Fin p)) (x : Fin p) (n C : ℕ) (A : Weighted S) :=
  q.probe C A (hit P x n q.2)

omit [DecidableEq S] in
theorem integrated (q : Tip S p) (P : Finset (Fin p)) (x y : Fin p) (n i j : ℕ)
    (G : Wiring p → ℝ) (A : Weighted S) :
    q.meet P x y n i j G A A =
      (A.eval (q.sample P x n i) * A.eval (q.sample P y n j) +
        A.eval (q.sample P y n i) * A.eval (q.sample P x n j)) * G q.2 := by
  unfold meet contact
  simp only [A.eval_right,A.eval_add,A.eval_mul]

omit [DecidableEq S] in
theorem all_ranks (q : Tip S p) (P : Finset (Fin p)) (x y : Fin p) (n C : ℕ)
    (G : Wiring p → ℝ) (A : Weighted S) :
    ∑ i : Fin C, ∑ j : Fin C, q.meet P x y n i j G A A =
      2 * (q.rankMass P x n C A * q.rankMass P y n C A * G q.2) := by
  simp only [integrated,← sum_mul,sum_add_distrib,← mul_sum]
  change ((q.rankMass P x n C A * q.rankMass P y n C A +
    q.rankMass P y n C A * q.rankMass P x n C A) * G q.2) = _
  ring

end Tip
end Mott

namespace Mott.Profile
set_option synthInstance.maxSize 512

open Tip Atlas BoxGrid Marked Marks
variable {L J k m n C : ℕ} [NeZero L] {h t r δ : ℝ}
variable {H l : ℕ} {ℓ : Layout H}
variable {P : Finset (Fin (L^3))} {x y : Fin (L^3)} {N G : Wiring (L^3) → ℝ}
variable (Y : MeshLaw (L^3) J (cubicRates L r) h t)

omit [NeZero L] in
theorem diagonal_bound {A : Weighted (Site L)} {η : ℝ} (ha : A.total = 1) (hs : sparse A η) :
    diagonal A A ≤ η := A.eval_upper ha fun z _ => hs z

theorem contact_grid (ht : Marks.Test P x y N G) (hl : l ≤ ℓ.d) (hz : ℓ.zoned L) (hL : 3 ≤ L)
    (hr : Room (Fintype.card (ℓ.Index l)) (L^3) J (6*ℓ.sideAt l) (ℓ.sideAt l ^ 3)
      k m t r 1 δ) (hk : k ≤ L^3) (n C : ℕ) :
    |(Y.draw (ℓ.Index l)).eval (fun z =>
      z.1.rankMass P x n C (ℓ.area L l z.2) * z.1.rankMass P y n C (ℓ.area L l z.2) * G z.1.2)| ≤
      (C:ℝ)^2 * (3*δ + 1/(ℓ.sideAt l:ℝ)^3) := by
  let v : ℓ.Offset l l := Classical.arbitrary _
  obtain ⟨R,hg,hx,hy⟩ := (hz.linked hL hl (le_refl l) r).2 v v (beside_self v)
  rw [inner_same] at hx hy
  let Q := Y.draw (ℓ.Index l)
  have hd : Q.eval (fun z => diagonal (ℓ.area L l z.2) (ℓ.area L l z.2)) ≤
      1/(ℓ.sideAt l:ℝ)^3 := Q.eval_upper (Y.draw_total _) fun z _ =>
    diagonal_bound (boxLaw_total _ _ _) (sparse_box hz (fun _ h => Layout.root_plot hl z.2 h))
  let F := fun (i j : Fin C) (z : Tip (Site L) (L^3) × ℓ.Index l) =>
    z.1.meet P x y n i j G (ℓ.area L l z.2) (ℓ.area L l z.2)
  have he (i j : Fin C) : |Q.eval (F i j)| ≤ 6*δ + 2*(1/(ℓ.sideAt l:ℝ)^3) := by
    have ha := hg.contact_mean Y ht hr hk n i j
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
  simp only [F,all_ranks,Weighted.eval_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  exact le_of_mul_le_mul_left hh (by norm_num)

end Mott.Profile
