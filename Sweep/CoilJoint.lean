module

public import Sweep.CoilLive

/-! # One estimate for renewal energy, actual arcs and total marked displacement -/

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

variable [NeZero L] {N m : ℕ} {R : ℝ}

open Spray

variable (S : Spray α)

def jointValue (q : α → ℝ) (B : Finset α) :=
  kernelEnergy D S B q + 3 * residualCost D S q B - 2 * flow q B ^ 2

def price (Q J N : ℕ) := 320 * (Q:ℝ)^3 + 6 * coilBill Q J N

theorem price_pos (Q J N : ℕ) : 0 ≤ price Q J N :=
  add_nonneg (by positivity) (mul_nonneg (by norm_num) (coilBill_pos _ _ _))

theorem joint_regular (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) {b : Site L → B} (hg : Compare (live D B c) (place s B) b Q)
    (hJ : L ≤ 2^J) (hn : window Q L ≤ 2^N) (hl : spanFactor N ≤ L) (h : 1 ≤ r * #B)
    (i : Axis) :
    jointValue D S (q₃ i) B ≤
      6 * flow (q₃ i) univ ^ 2 + price Q J N * (#B + chargeMass s q₃ B) := by
  unfold jointValue price
  linarith only [live_shift_cost D S hs hb hc hr hp h (q₃ i),
    live_centered D S hs hb hc hr hp hu hf hg i,residual_compare D S hs hb hc hr (q₃ i),
    live_linear D S hs hb hc hr hp hu hf hg hJ hn hl i]

theorem joint_small (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r)
    (hi : Isolated D B C c) (he : Small D (B \ C) q m) (hq : ∀ z, |q z| ≤ 1) :
    jointValue D S q B ≤ 4 * smallCost (B \ C) m + jointValue D S q C := by
  obtain ⟨p,he,hp⟩ := he
  have hm := mesh_invariant (isolated_rest D hc hi).2.1
  have hh : flow q B = flow q C := by
    have ht := exact_zero D he hm (Subset.refl _)
    unfold flow at ht ⊢
    rw [← sum_sdiff hi.1,ht,zero_add]
  rw [jointValue,jointValue,hh,energy_add D S hs hb hc hr hi,
    residual_isolate D S hs hb hc hr hi he,smallCost]
  linarith only [gauge_bound D S hs hb hm he hp hq]

theorem joint_rare (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hq : ∀ z, |q z| ≤ 1) :
    jointValue D S q B ≤ 6 * flow q univ ^ 2 + 4 * worst r (univ : Finset α) := by
  have he := energy_worst D S hs hb hc hr hp (by linarith) hq
  have hh := residual_worst D S hs hb hc hr hp (by linarith) hq
  have hn : (#B:ℝ) ≤ #(univ : Finset α) := by exact_mod_cast card_le_card (subset_univ B)
  have hw : worst r B ≤ worst r (univ : Finset α) := by unfold worst; gcongr
  unfold jointValue
  unfold worst at hh hw ⊢
  linarith only [he,hh,hw,sq_nonneg (flow q B),sq_nonneg (#B * (1/r+1))]

end Mott.Wind.Resolvent
