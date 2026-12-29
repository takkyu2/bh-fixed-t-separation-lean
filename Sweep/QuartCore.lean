module

public import Sweep.QuartWeight

/-! # Controlling the mean contribution of a well probed component -/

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

open Sweep.Current
variable {δ : ℝ} {i : Axis}

open Spray

variable (S : Spray α)


theorem small_mean (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hn : 1 ≤ r / 4096 * #B) (q : α → ℝ) :
    kernelEnergy D S B q ≤ kernelEnergy D S B (centered S q B) +
      (1/2048)*flow q B ^ 2 := by
  have hv : 4096 ≤ flow S.p B := by
    simp only [flow,hr,sum_const,nsmul_eq_mul]
    linarith only [hn]
  rw [centered_energy D S hs hb hc (fun x => Or.inr (hr x))]
  refine add_le_add le_rfl ?_
  rw [average,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < flow S.p B)]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (flow q B)),
    mul_nonneg hp.le (sq_nonneg (flow q B))]

def quartPrice (Q J N : ℕ) := 480 * (Q:ℝ)^3 + 4 * coilBill Q J N

theorem quartPrice_nn (Q J N : ℕ) : 0 ≤ quartPrice Q J N := by
  have := coilBill_pos Q J N
  unfold quartPrice
  positivity

theorem quart_axis (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) {b : Site L → C} (he : corePart D m B = C)
    (hg : Compare (live D C c) (place s C) b Q)
    (hJ : L ≤ 2^J) (hn : window Q L ≤ 2^N) (hl : spanFactor N ≤ L) (hm : 8*m+3 ≤ L)
    (hd : 1 ≤ r / 4096 * #C) (i : Axis) :
    quartCost D S m c P (q₃ i) ≤
      4 * flow (q₃ i) univ ^ 2 + quartPrice Q J N * (#C + chargeMass s q₃ C) +
      (5/2048) * flow (q₃ i) C ^ 2 := by
  subst C
  have h₀ := mesh_invariant (core_isolated D hc m).2.1
  have h₁ := primitive_zero (closed (skipped_closed D m c P))
    (primitive_skipped D hb hf hm i c P)
  have h₂ := primitive_zero (isolated_rest D hc (core_isolated D hc m)).2.1
    (primitive_outside D hb hc hf hm i)
  subst B
  have ht := mark_compare D S hs hb hr hp hu c P (q₃ i) (Q := m) (by linarith only [hd])
  dsimp only at ht
  rw [h₁,h₂] at ht
  dsimp only [quartCost,quartPrice]
  linarith only [ht,small_mean D S hs hb h₀ hr hp hd (q₃ i),
    live_centered D S hs hb h₀ hr hp hu hf hg i,
    live_linear D S hs hb h₀ hr hp hu hf hg hJ hn hl i]

end Mott.Wind.Resolvent
