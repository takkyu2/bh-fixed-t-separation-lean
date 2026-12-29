module

public import Sweep.TicketGrid

/-! # Using the other sign in the local split and merge balance -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S} {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Ticket S}

variable {q : Tip S p} {x y : S}

variable [Nonempty ι] {V : Type} [Fintype V] [Nonempty V] {M : ℕ}
variable {Z : ℝ} {P : MeshLaw p J B h t} {R : Bench ι V S}

namespace Bench

theorem Good.minus (P : MeshLaw p J B h t) (hg : R.Good B r a M)
    (ht : Room (Fintype.card ι) p J a M k (2*m) t r 1 δ)
    (hm : 2*m ≤ k) (i j : ℕ) :
    |(P.draw ι).eval
      (fun z => (-1) * z.1.link k i j (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*1*(P.draw ι).eval
        (fun z => z.1.bill k m i j (R.lhs z.2) (R.rhs z.2)) := by
  let W := fun (_ : ι) (_ : Tip S p) => (-1:ℝ)
  have hw (l) (q : Tip S p) : |W l q| ≤ 1 := by simp [W]
  have hu (u v : V) : Ticket.Uses (R.ticket i j u v) W m := fun _ _ _ _ => rfl
  refine R.slot_estimate i j hm P.law zero_le_one hw fun u v =>
    P.ticket_drift (F := R.ticket i j u v) R.apart (hg.2 u v) ht.rate ht.width ht.jam
      ht.fits (fun l => ?_) ht.price ((hu u v).sway zero_le_one hw R.apart)
      ht.cut ht.pos ht.spread ht.cost
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hg.1 l))
    (mul_nonneg P.positive.le (Nat.cast_nonneg _))).trans ht.sites

end Bench
end Mott

namespace Mott.Marked
set_option synthInstance.maxSize 512


variable {L J p : ℕ} [NeZero L] {h t r : ℝ}

open Tip Atlas BoxGrid
variable {H C k m l : ℕ} {ℓ : Layout H} {Z δ ξ : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) h t)

theorem negative_drift (hl : l ≤ ℓ.d) (hz : ℓ.zoned L) (hL : 3 ≤ L)
    (ht : Room (Fintype.card (ℓ.Index l)) (L^3) J (6*ℓ.sideAt l) (ℓ.sideAt l ^ 3)
      k (2*m) t r 1 δ) (hm : 2*m ≤ k) (hu : rapid P ℓ l k ξ) (C : ℕ) :
    (P.draw (ℓ.Index l)).eval (fun z =>
      (-1)*z.1.sumLink C k (ℓ.area L l z.2)) ≤
      outlay C δ 1 ξ (P.law.eval (fun q => mass m q.2) - P.law.eval (fun q => mass k q.2)) := by
  let v : ℓ.Offset l l := Classical.arbitrary _
  obtain ⟨R,hg,hx,hy⟩ := (hz.linked hL hl (le_refl l) r).2 v v (beside_self v)
  rw [inner_same] at hx hy
  let Q := P.draw (ℓ.Index l)
  let W := fun _z : Tip (Site L) (L^3) × ℓ.Index l => (-1:ℝ)
  let F := fun (i j : Fin C) (z : Tip (Site L) (L^3) × ℓ.Index l) =>
    W z * z.1.link k i j (ℓ.area L l z.2) (ℓ.area L l z.2)
  let gap := P.law.eval (fun q => mass m q.2) - P.law.eval (fun q => mass k q.2)
  have he (i j : Fin C) : Q.eval (F i j) ≤ 2*δ + 2*1*(gap + gap + ξ + ξ) := by
    have ha := hg.minus P ht hm i j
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
