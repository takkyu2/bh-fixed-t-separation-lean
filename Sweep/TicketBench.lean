module

public import Sweep.TicketError

/-! # Mean split and merge terms over a disjoint family of physical test boxes -/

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

namespace Tip

def link (q : Tip S p) (k i j : ℕ) (A B : Weighted S) :=
  A.eval fun x => B.eval (q.slotGap k i j x)

def sudden (q : Tip S p) (k i j : ℕ) (A B : Weighted S) :=
  A.eval fun x => B.eval (q.fast k i j x)

def spread (q : Tip S p) (k m : ℕ) (A : Weighted S) := A.eval (q.rim k m)

def bill (q : Tip S p) (k m i j : ℕ) (A B : Weighted S) :=
  q.spread k m A + q.spread k m B + q.sudden k i j A B + q.sudden k j i B A

theorem bill_eq (q : Tip S p) (k m i j : ℕ) {A B : Weighted S}
    (ha : A.total = 1) (hb : B.total = 1) :
    A.eval (fun x => B.eval fun y => q.rim k m x + q.rim k m y +
      q.fast k i j x y + q.fast k j i y x) = q.bill k m i j A B := by
  simp only [Weighted.eval_add,Weighted.const_eval _ hb,Weighted.const_eval _ ha,
    bill,spread,sudden]
  rw [B.eval_swap A]

end Tip
namespace Bench
variable (R : Bench ι V S) (i j : ℕ)

def ticket (u v : V) (l : ι) : Ticket S := ⟨R.test u v l,i,j⟩

def churnMean (k : ℕ) (z : Tip S p × ι) :=
  (unif V).eval fun u => (unif V).eval fun v => (R.ticket i j u v z.2).delta k z.1

omit [Fintype ι] [Nonempty ι] in
theorem slot_residual (hm : 2*m ≤ k) (z : Tip S p × ι) :
    |z.1.link k i j (R.lhs z.2) (R.rhs z.2) - R.churnMean i j k z| ≤
      2*z.1.bill k m i j (R.lhs z.2) (R.rhs z.2) := by
  rw [Tip.link,← Tip.bill_eq (A := R.lhs z.2) (B := R.rhs z.2) _ _ _ _ _
    (scatter_total R.left z.2) (scatter_total R.right z.2),
    R.bilinear,R.bilinear,churnMean,← Weighted.eval_mul]
  refine (unif V).eval_close le_rfl fun u _ => ?_
  rw [← Weighted.eval_mul]
  exact (unif V).eval_close le_rfl fun v _ => (R.ticket i j u v z.2).slot_error hm _

omit [DecidableEq S] in
theorem slot_average (P : Weighted (Tip S p))
    (hu : ∀ u v, |P.eval (fun q => ∑ l, W l q * (R.ticket i j u v l).delta k q)| ≤
        2*δ*Fintype.card ι) :
    |(P.paired (unif ι)).eval (fun z => W z.2 z.1 * R.churnMean i j k z)| ≤ 2*δ := by
  simp only [churnMean,← Weighted.eval_mul]
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun u _ => ?_
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun v _ => ?_
  rw [Weighted.paired_eval]
  simp only [unif_eval,Weighted.eval_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr (hu u v)

theorem slot_estimate (hm : 2*m ≤ k) (P : Weighted (Tip S p)) (hK : 0 ≤ K) (hw : ∀ i q, |W i q| ≤ K)
    (hu : ∀ u v, |P.eval (fun q => ∑ l, W l q * (R.ticket i j u v l).delta k q)| ≤
        2*δ*Fintype.card ι) :
    |(P.paired (unif ι)).eval
      (fun z => W z.2 z.1 * z.1.link k i j (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*K*(P.paired (unif ι)).eval
        (fun z => z.1.bill k m i j (R.lhs z.2) (R.rhs z.2)) := by
  rw [← Weighted.eval_mul]
  refine Weighted.transfer_abs _ (R.slot_average i j P hu) le_rfl (fun z _ => ?_)
  rw [← mul_sub,abs_mul,mul_comm 2 K,mul_assoc]
  exact mul_le_mul (hw _ _) (R.slot_residual i j hm _) (abs_nonneg _) hK

end Bench
end Mott
