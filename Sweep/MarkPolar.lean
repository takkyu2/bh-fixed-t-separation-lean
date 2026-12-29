module

public import Sweep.MarkRare

/-! # Two real tests for each complex charge on the retained circuit -/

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

def sectionR (e : Bool) (v : ℂ) := if e then v.re else v.im

theorem polar_energy (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    {s : B → Sweep.Site L} {b : Sweep.Site L → B}
    (hg : Compare (live D B c) s b Q) (q : α → ℝ) (v : B → ℂ) (e : Bool)
    (hv : ∀ x : B, q x = sectionR e (v x)) :
    kernelEnergy D S B (centered S q B) ≤
      80 * (Q:ℝ)^3 * Sweep.Chain.budget s v := by
  let u := datum B (leaving D S B (centered S q B))
  have hm : ∑ z, u z = 0 := live_center_mean D S hs hb hc hr hp q
  have hk := live_markov D hb hc
  have ht := (leaving_tilt D S hs hb hc hr (centered S q B)).coercive
    hk.flip (by linarith) (by linarith)
  change Sweep.Chain.energy (live D B c)ᵀ u ≤ 4 * ∑ x, u x * datum B (centered S q B) x at ht
  simp_rw [energy_flip,mul_comm (u _) (datum _ _ _),centered_sum S hr q u hm] at ht
  have he : (∑ x, datum B q x * u x)^2 ≤ ‖∑ x, v x * u x‖^2 := by
    rw [Sweep.Current.norm_square]
    simp only [datum,hv,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add]
    cases e <;> simp only [sectionR,Bool.false_eq_true,↓reduceIte] <;>
      first | exact le_add_of_nonneg_left (sq_nonneg _) | exact le_add_of_nonneg_right (sq_nonneg _)
  have hh := he.trans (hg.dual hk v hm)
  have hn := budget_pos s v
  have hw := hh.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [live_energy D S hs hc,centered_sum S hr q _ hm]
  change 2 * (∑ z, datum B q z * u z) - _ ≤
    80 * (Q:ℝ)^3 * Sweep.Chain.budget s v
  have hp' := mul_nonneg (pow_nonneg (Nat.cast_nonneg Q) 3) hn
  have ha : (∑ x, datum B q x * u x) ≤
      40 * (Q:ℝ)^3 * Sweep.Chain.budget s v := by
    by_contra! he
    have hz : 0 < ∑ x, datum B q x * u x := by linarith only [he,hp']
    linarith only [hw,mul_lt_mul_of_pos_right he hz]
  linarith only [ha,square_pos (datum B (centered S q B))]

end Mott.Wind.Resolvent
