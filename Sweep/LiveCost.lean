module

public import Sweep.LiveTrace

/-! # Energy estimate for the actual centered pin law -/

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

theorem live_center_mean (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (q : α → ℝ) :
    ∑ z, datum B (leaving D S B (centered S q B)) z = 0 := by
  have ht := (leaving_tilt D S hs hb hc hr (centered S q B)).mean
    (live_markov D hb hc).flip
  rw [datum_sum B (centered S q B),flow_centered S (hs.1 c) hc,sub_sub_cancel] at ht
  exact (mul_eq_zero.mp ht).resolve_left hp.ne'

omit [Fintype α] in
theorem centered_sum (hr : ∀ z, S.p z = r) (q : α → ℝ) (u : B → ℝ) (hu : ∑ x, u x = 0) :
    (∑ x, datum B (centered S q B) x * u x) = ∑ x, datum B q x * u x := by
  simp only [datum,centered,hr,sub_mul,sum_sub_distrib,← mul_sum,hu,mul_zero,sub_zero]

theorem live_energy_bound [NeZero L] (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    {s : B → Sweep.Site L} {b : Sweep.Site L → B}
    (hg : Compare (live D B c) s b Q) (q : α → ℝ) :
    kernelEnergy D S B (centered S q B) ≤
      80 * (Q:ℝ)^3 * budget s (fun z => q z) := by
  let u := datum B (leaving D S B (centered S q B))
  have hm : ∑ z, u z = 0 := live_center_mean D S hs hb hc hr hp q
  have hk := live_markov D hb hc
  have ht := (leaving_tilt D S hs hb hc hr (centered S q B)).coercive
    hk.flip (by linarith) (by linarith)
  change Sweep.Chain.energy (live D B c)ᵀ u ≤ 4 * ∑ x, u x * datum B (centered S q B) x at ht
  simp_rw [energy_flip,mul_comm (u _) (datum _ _ _),centered_sum S hr q u hm] at ht
  have hh := hg.dual_real hk (datum B q) hm
  have hn := budget_pos s (fun z => (datum B q z:ℂ))
  have hw := hh.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [live_energy D S hs hc,centered_sum S hr q _ hm]
  change 2 * (∑ z, datum B q z * u z) - _ ≤
    80 * (Q:ℝ)^3 * budget s (fun z => datum B q z)
  have hp' := mul_nonneg (pow_nonneg (Nat.cast_nonneg Q) 3) hn
  have ha : (∑ x, datum B q x * u x) ≤
      40 * (Q:ℝ)^3 * budget s (fun z => datum B q z) := by
    by_contra! he
    have hz : 0 < ∑ x, datum B q x * u x := by linarith only [he,hp']
    linarith only [hw,mul_lt_mul_of_pos_right he hz]
  linarith only [ha,square_pos (datum B (centered S q B))]

end Mott.Wind.Resolvent
