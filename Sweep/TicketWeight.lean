module

public import Sweep.TicketBench

/-! # A reciprocal weight determined by a local census of long cycles -/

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

namespace Tip

def localMass (q : Tip S p) (m : ℕ) (A : Weighted S) := A.eval (q.census m)
def buffer (q : Tip S p) (m : ℕ) (Z : ℝ) (A : Weighted S) := q.localMass m A + Z⁻¹

omit [NeZero p] in
theorem localMass_nonneg (q : Tip S p) (m : ℕ) (A : Weighted S) :
    0 ≤ q.localMass m A := A.eval_nonneg fun x _ => q.census_nonneg m x

omit [NeZero p] in
theorem buffer_pos (q : Tip S p) (m : ℕ) (hz : 0 < Z) (A : Weighted S) :
    0 < q.buffer m Z A := add_pos_of_nonneg_of_pos (q.localMass_nonneg m A) (inv_pos.mpr hz)

omit [NeZero p] in
theorem coef_bound (q : Tip S p) (m : ℕ) (hz : 0 < Z) (A : Weighted S) :
    |(q.buffer m Z A)⁻¹| ≤ Z := by
  rw [abs_of_pos (inv_pos.mpr (q.buffer_pos m hz A))]
  exact (inv_le_inv₀ (q.buffer_pos m hz A) (inv_pos.mpr hz)).mpr
    (le_add_of_nonneg_left (q.localMass_nonneg m A)) |>.trans_eq (inv_inv _)

end Tip

namespace Bench

omit [Fintype ι] [Nonempty ι] [Nonempty V] [NeZero p] in
theorem uses_slots (R : Bench ι V S) (i j m : ℕ) (Z : ℝ) (u v : V) :
    Ticket.Uses (R.ticket i j u v)
      (fun l (q : Tip S p) => (q.buffer m Z (R.lhs l))⁻¹) m := by
  intro l q q' he
  simp only [Tip.buffer,Tip.localMass,lhs,scatter,Weighted.push_eval]
  have hh : (fun x => q.census m (R.left l x)) = (fun x => q'.census m (R.left l x)) :=
    funext fun x => he _ (R.first l x)
  rw [hh]

theorem Good.reciprocal (P : MeshLaw p J B h t) (hg : R.Good B r a M)
    (ht : Room (Fintype.card ι) p J a M k (2*m) t r Z δ) (hz : 0 < Z)
    (hm : 2*m ≤ k) (i j : ℕ) :
    |(P.draw ι).eval
      (fun z => (z.1.buffer m Z (R.lhs z.2))⁻¹ * z.1.link k i j (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*Z*(P.draw ι).eval
        (fun z => z.1.bill k m i j (R.lhs z.2) (R.rhs z.2)) := by
  let W := fun l (q : Tip S p) => (q.buffer m Z (R.lhs l))⁻¹
  have hw (l) (q : Tip S p) : |W l q| ≤ Z := q.coef_bound m hz _
  refine R.slot_estimate i j hm P.law hz.le hw fun u v =>
    P.ticket_drift (F := R.ticket i j u v) R.apart (hg.2 u v) ht.rate ht.width ht.jam
      ht.fits (fun l => ?_) ht.price ((R.uses_slots i j m Z u v).sway hz.le hw R.apart)
      ht.cut ht.pos ht.spread ht.cost
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hg.1 l))
    (mul_nonneg P.positive.le (Nat.cast_nonneg _))).trans ht.sites

end Bench
end Mott
