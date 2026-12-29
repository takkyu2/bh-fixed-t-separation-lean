module

public import Sweep.ContactRank

/-! # A uniform rank estimate over disjoint test regions -/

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


variable [Nonempty ι] {V : Type} [Fintype V] [Nonempty V] {M : ℕ}
  {R : Bench ι V S}

namespace Tip

def meet (q : Tip S p) (P : Finset (Fin p)) (x y : Fin p) (n i j : ℕ)
    (G : Wiring p → ℝ) (U W : Weighted S) :=
  U.eval fun z => W.eval (q.contact P x y n i j G z)

end Tip

def diagonal (U W : Weighted S) := U.eval fun z => W.eval fun w => flag (z = w)

namespace Bench

def contactMean (R : Bench ι V S) (P : Finset (Fin p)) (x y : Fin p) (n i j : ℕ)
    (N : Wiring p → ℝ) (z : Tip S p × ι) :=
  (unif V).eval fun u => (unif V).eval fun v => (R.ticket i j u v z.2).joint P x y n N z.1

omit [Fintype ι] [Nonempty ι] [Nonempty V] in
theorem mean_residual (ht : Test P x y N G) (R : Bench ι V S) (z : Tip S p × ι) :
    |z.1.meet P x y n i j G (R.lhs z.2) (R.rhs z.2) -
      R.contactMean P x y n i j N z| ≤ 2 * diagonal (R.lhs z.2) (R.rhs z.2) := by
  rw [Tip.meet,diagonal,R.bilinear,R.bilinear,contactMean,← Weighted.eval_mul]
  refine (unif V).eval_close le_rfl fun u _ => ?_
  rw [← Weighted.eval_mul]
  exact (unif V).eval_close le_rfl fun v _ => (R.ticket i j u v z.2).contact_residual ht _ _

theorem Good.visit_mean (Y : MeshLaw p J B h t) (ht : Test P x y N G) (hg : R.Good B r a M)
    (hr : Room (Fintype.card ι) p J a M k m t r 1 δ) (hk : k ≤ p) (n i j : ℕ) :
    |(Y.draw ι).eval (R.contactMean P x y n i j N)| ≤ 6*δ := by
  have ht₁ : 1 ≤ (p:ℝ)/k :=
    (one_le_div (Nat.cast_pos.mpr hr.cut)).mpr (Nat.cast_le.mpr hk)
  have hs : Operations.cost hr.H 1 0 ≤ δ^2 * Fintype.card ι := by
    refine le_trans ?_ hr.spread
    refine le_trans ?_ (le_mul_of_one_le_left ?_ (one_le_pow₀ ht₁))
    · unfold Operations.cost; simp
    unfold Operations.cost; positivity
  unfold contactMean
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun u _ => ?_
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun v _ => ?_
  rw [MeshLaw.draw,Weighted.paired_eval]
  simp only [unif_eval,Weighted.eval_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr
  refine Y.joint_drift (F := R.ticket i j u v) ht.unit R.apart (hg.2 u v)
    hr.rate hr.width hr.jam hr.fits (fun l => ?_) hr.price P x y n hr.pos hs hr.cost
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hg.1 l))
    (mul_nonneg Y.positive.le (Nat.cast_nonneg _))).trans hr.sites

theorem Good.contact_mean (Y : MeshLaw p J B h t) (ht : Test P x y N G) (hg : R.Good B r a M)
    (hr : Room (Fintype.card ι) p J a M k m t r 1 δ) (hk : k ≤ p) (n i j : ℕ) :
    |(Y.draw ι).eval (fun z => z.1.meet P x y n i j G (R.lhs z.2) (R.rhs z.2))| ≤
      6*δ + 2*(Y.draw ι).eval (fun z => diagonal (R.lhs z.2) (R.rhs z.2)) := by
  rw [← Weighted.eval_mul]
  exact Weighted.transfer_abs _ (hg.visit_mean Y ht hr hk n i j) le_rfl
    fun z _ => mean_residual ht R z

end Bench

end Mott
