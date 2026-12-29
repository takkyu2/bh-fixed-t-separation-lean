module

public import Sweep.FoldCost

/-! # Lower bound and control of small isolated components -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)


variable (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)


omit [Fintype α] in
theorem datum_price (B : Finset α) (hq : ∀ z, |q z| ≤ 1) :
    square (datum B q) ≤ #B := by
  have he (z : B) : datum B q z ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hq z) 2).trans_eq (one_pow _)
  simpa only [square,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe]
    using sum_le_sum (s:=univ) fun z _ => he z

include hs hb hc hr hp hu

theorem energy_floor (hq : ∀ z, |q z| ≤ 1) :
    -(#B:ℝ) ≤ kernelEnergy D S B q := by
  have ht := leaving_tilt D S hs hb hc hr q
  have hk := (live_markov _ hb hc).flip
  have hu' := ht.coercive hk (by linarith) (by linarith)
  rw [live_energy D S hs hc]
  simp_rw [mul_comm (datum B q _) (datum B (leaving D S B q) _)]
  linarith only [hu',hk.energy_pos (datum B (leaving D S B q)),datum_price B hq]

theorem small_removed (hf : Embedded D s q₃) (hm : 8*m+3 ≤ L) (i : Axis) :
    |kernelEnergy D S B (q₃ i) - kernelEnergy D S (corePart D m B) (q₃ i)| ≤
      ((#B - #(corePart D m B):ℕ):ℝ)*(4+10*(m:ℝ)^2) := by
  have hi := core_isolated D hc m
  have he := mesh_invariant (isolated_rest D hc hi).2.1
  rw [← card_sdiff_of_subset (core_subset D m B),energy_add D S hs hb hc hr hi,add_sub_cancel_right,abs_le]
  obtain ⟨p,hp',ht⟩ := outside_small D hb hc hf hm i
  have hq : ∀ z, |q₃ i z| ≤ 1 := fun z => (hf.2 i c z).1
  refine ⟨le_trans (neg_le_neg (le_mul_of_one_le_right (by positivity)
    (by linarith only [sq_nonneg (m:ℝ)]))) (energy_floor D S hs hb he hr hp hu hq),
    gauge_bound D S hs hb he hp' ht hq⟩

end Mott.Wind.Resolvent
