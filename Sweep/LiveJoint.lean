module

public import Sweep.LiveBound

/-! # Recovering the uncentered energy as soon as the large component has one expected pin -/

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

open Spray

variable (S : Spray α)

theorem live_uncentered [NeZero L] (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = C) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    {s : C → Sweep.Site L} {b : Sweep.Site L → C}
    (hg : Compare (live D C c) s b Q) (hn : 1 ≤ r * #C) (q : α → ℝ) :
    kernelEnergy D S C q ≤ 2 * flow q C ^ 2 + chargeCost s Q q := by
  have hv : 1 ≤ flow S.p C := by
    simp only [flow,hr,sum_const,nsmul_eq_mul]
    rwa [mul_comm]
  have hd : (2-r) * average S q C * flow q C ≤ 2 * flow q C ^ 2 := by
    rw [average,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le hv)]
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (flow q C)),
      mul_nonneg hp.le (sq_nonneg (flow q C))]
  have hn' := budget_pos s (fun z => (q z:ℂ))
  have ht : 0 ≤ traceBill s Q (datum C q) := by
    unfold traceBill traceCost
    simp only [datum]
    positivity
  rw [centered_energy D S hs hb hc (fun z => Or.inr (hr z)),chargeCost]
  linarith only [hd,ht,live_energy_bound D S hs hb hc hr hp hu hg q]

theorem joint_estimate [NeZero L] (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hq : ∀ z, |q z| ≤ 1) :
    kernelEnergy D S B q ≤ 2 * flow q B ^ 2 + geometry D r L c B q := by
  rw [← sub_le_iff_le_add']
  refine le_csInf (show (costs D r L c B q).Nonempty from ⟨worst r B,.inl rfl⟩) ?_
  rintro y (rfl|⟨Q,⟨φ,he,ht⟩,rfl⟩|⟨C,Q,s,b,hn,hi,⟨φ,he,ht⟩,hk,rfl⟩)
  · exact ((sub_le_self _ (by positivity)).trans (energy_worst D S hs hb hc hr hp
      (by linarith) hq)).trans (le_add_of_nonneg_right (by positivity))
  · exact (sub_le_self _ (by positivity)).trans (gauge_bound D S hs hb hc he ht hq)
  have hm := mesh_invariant hi.2.1
  have ha := live_uncentered D S hs hb hm hr hp hu
    (hk.compare (live_markov D hb hm)) hn q
  have hm' := mesh_invariant (isolated_rest D hc hi).2.1
  have hz := exact_zero D he hm' (Subset.refl _)
  have hf : flow q B = flow q C := by
    unfold flow at hz ⊢
    rw [← sum_sdiff hi.1,hz,zero_add]
  rw [hf,energy_add D S hs hb hc hr hi,smallCost]
  linarith only [ha,gauge_bound D S hs hb hm' he ht hq]

end Mott.Wind.Resolvent
