module

public import Sweep.TicketLoss

/-! # Exchange across a full subcube with one estimate for all the observed ranks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512


variable {L J p : ℕ} [NeZero L] {h t r : ℝ}

open Tip Atlas BoxGrid
variable {H C k m l : ℕ} {ℓ : Layout H} {Z δ ξ : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) h t)

theorem inner_same (ℓ : Layout H) (L l : ℕ) [NeZero L] (v : ℓ.Offset l l) :
    ℓ.small L l l v = ℓ.area L l := by
  funext i
  have he : ℓ.sub l l i v = ℓ.root l i := by
    funext j
    have hw : (v j).val < 1 := (v j).isLt.trans_eq (by rw [Nat.sub_self,pow_zero])
    unfold Layout.sub child
    simp only [show (v j).val = 0 from by omega,add_zero,Nat.sub_self,
      pow_zero,mul_one]
  rw [Layout.small,he]
  rfl

theorem average_spread (ℓ : Layout H) (l k m : ℕ) :
    (P.draw (ℓ.Index l)).eval (fun z => z.1.spread k m (ℓ.area L l z.2)) =
    P.law.eval (fun q => mass m q.2) - P.law.eval (fun q => mass k q.2) := by
  rw [MeshLaw.draw,Weighted.paired_eval,Weighted.eval_swap]
  have hh (i) := spread_mean P (A := ℓ.area L l i) (boxLaw_total _ _ _) k m
  simp_rw [hh]
  exact Weighted.const_eval _ (unif_total _) _

def rapid (P : MeshLaw (L^3) J (cubicRates L r) h t) (ℓ : Layout H) (l k : ℕ)
    (ξ : ℝ) := ∀ i j : ℕ, (P.draw (ℓ.Index l)).eval (fun z =>
      z.1.sudden k i j (ℓ.area L l z.2) (ℓ.area L l z.2)) ≤ ξ

def outlay (C : ℕ) (δ Z ξ gap : ℝ) := (C:ℝ)^2 * (2*δ + 2*Z*(gap + gap + ξ + ξ))

theorem average_drift (hl : l ≤ ℓ.d) (hz : ℓ.zoned L) (hL : 3 ≤ L)
    (ht : Room (Fintype.card (ℓ.Index l)) (L^3) J (6*ℓ.sideAt l) (ℓ.sideAt l ^ 3)
      k (2*m) t r Z δ) (hZ : 0 < Z) (hm : 2*m ≤ k) (hu : rapid P ℓ l k ξ) (C : ℕ) :
    (P.draw (ℓ.Index l)).eval (fun z =>
      (z.1.buffer m Z (ℓ.area L l z.2))⁻¹*z.1.sumLink C k (ℓ.area L l z.2)) ≤
      outlay C δ Z ξ (P.law.eval (fun q => mass m q.2) - P.law.eval (fun q => mass k q.2)) := by
  let v : ℓ.Offset l l := Classical.arbitrary _
  obtain ⟨R,hg,hx,hy⟩ := (hz.linked hL hl (le_refl l) r).2 v v (beside_self v)
  rw [inner_same] at hx hy
  let Q := P.draw (ℓ.Index l)
  let W := fun z : Tip (Site L) (L^3) × ℓ.Index l => (z.1.buffer m Z (ℓ.area L l z.2))⁻¹
  let F := fun (i j : Fin C) (z : Tip (Site L) (L^3) × ℓ.Index l) =>
    W z * z.1.link k i j (ℓ.area L l z.2) (ℓ.area L l z.2)
  let gap := P.law.eval (fun q => mass m q.2) - P.law.eval (fun q => mass k q.2)
  have he (i j : Fin C) : Q.eval (F i j) ≤ 2*δ + 2*Z*(gap + gap + ξ + ξ) := by
    have ha := hg.reciprocal P ht hZ hm i j
    rw [hx,hy] at ha
    simp only [Tip.bill,Weighted.eval_add,average_spread] at ha
    exact ((le_abs_self _).trans ha).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right (hu i j) _) (hu j i))
        (by positivity)) _)
  simp only [sumLink,mul_sum]
  rw [Q.eval_sum univ (fun (i : Fin C) z => ∑ j, F i j z)]
  simp_rw [Q.eval_sum univ (fun (j : Fin C) z => F _ j z)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,outlay,gap]
  ring

end Mott.Marked
