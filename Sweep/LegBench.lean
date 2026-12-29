module

public import Sweep.LegDrift
public import Sweep.ContactBench

/-! # Endpoint-weighted joint visits averaged over a bench -/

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


variable {A : S → S → ℝ}

omit [NeZero p] [DecidableEq S] in
theorem contract_sensor (hA : ∀ z w, |A z w| ≤ 1) (x y : Fin p) (q : Tip S p)
    {a b c : ℝ} (h : |a-b| ≤ c) : |sensor A x y q*a - sensor A x y q*b| ≤ c := by
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sensor_unit hA x y q)).trans h

namespace Bench

theorem Good.sensor_visit (hA : ∀ z w, |A z w| ≤ 1) (Y : MeshLaw p J B h t) (ht : Test P x y N G) (hg : R.Good B r a M)
    (hr : Room (Fintype.card ι) p J a M k m t r 1 δ) (hk : k ≤ p) (n i j : ℕ) :
    |(Y.draw ι).eval (fun z => sensor A x y z.1 * R.contactMean P x y n i j N z)| ≤ 6*δ := by
  have ht₁ : 1 ≤ (p:ℝ)/k :=
    (one_le_div (Nat.cast_pos.mpr hr.cut)).mpr (Nat.cast_le.mpr hk)
  have hs : Operations.cost hr.H 1 0 ≤ δ^2 * Fintype.card ι := by
    refine le_trans ?_ hr.spread
    refine le_trans ?_ (le_mul_of_one_le_left ?_ (one_le_pow₀ ht₁))
    · unfold Operations.cost; simp
    unfold Operations.cost; positivity
  unfold contactMean
  simp only [← Weighted.eval_mul]
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun u _ => ?_
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun v _ => ?_
  rw [MeshLaw.draw,Weighted.paired_eval]
  simp only [unif_eval,Weighted.eval_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr
  refine Y.sensor_joint (F := R.ticket i j u v) hA ht.unit R.apart (hg.2 u v)
    hr.rate hr.width hr.jam hr.fits (fun l => ?_) hr.price P x y n hr.pos hs hr.cost
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hg.1 l))
    (mul_nonneg Y.positive.le (Nat.cast_nonneg _))).trans hr.sites

theorem Good.sensor_contact (hA : ∀ z w, |A z w| ≤ 1) (Y : MeshLaw p J B h t) (ht : Test P x y N G) (hg : R.Good B r a M)
    (hr : Room (Fintype.card ι) p J a M k m t r 1 δ) (hk : k ≤ p) (n i j : ℕ) :
    |(Y.draw ι).eval (fun z => sensor A x y z.1 * z.1.meet P x y n i j G (R.lhs z.2) (R.rhs z.2))| ≤
      6*δ + 2*(Y.draw ι).eval (fun z => diagonal (R.lhs z.2) (R.rhs z.2)) := by
  rw [← Weighted.eval_mul]
  exact Weighted.transfer_abs _ (hg.sensor_visit hA Y ht hr hk n i j) le_rfl
    fun z _ => contract_sensor hA x y z.1 (mean_residual ht R z)

end Bench

end Mott
