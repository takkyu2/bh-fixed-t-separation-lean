module

public import Sweep.QuartCore

/-! # Additional cost of the fourth moment on a regular component -/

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


def quartExtra (m : ℕ) (s : α → Site L) (q₃ : Axis → α → ℝ) (R δ : ℝ)
    (i : Axis) (c : Toss ι) (P : Finset α) :=
  let A := corePart D m (mesh (D.run c) P)
  δ * quartCost D S m c P (q₃ i) + 5 * tested R s q₃ (kernelEnergy D S A)

theorem quart_decompose (m : ℕ) (s : α → Site L) (q₃ : Axis → α → ℝ) (R : ℝ)
    (hδ : 0 ≤ δ) (i : Axis) (c : Toss ι) (P : Finset α) :
    (quartModes s q₃ R i hδ).weigh (quartCost D S m c P) =
      tested R s q₃ (account D S m c P) + quartExtra D S m s q₃ R δ i c P := by
  rw [quart_modes]
  simp only [quartCost,quartExtra,tested,scan_add,scan_mul]
  ring

theorem quart_tested (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2) (hf : Embedded D s q₃)
    {b : Site L → B} (hg : Compare (live D B c) (place s B) b Q)
    (hd : 1 ≤ r / 4096 * #B) (hR : 0 < R) (hL : R ≤ L) :
    tested R s q₃ (kernelEnergy D S B) ≤
      bulkRate Q R * (3 * #B + chargeMass s q₃ B) + 1/2048 * chargeMass s q₃ B := by
  apply le_trans _ (add_le_add (bulk_sum D S hs hb hc hr hp hu hg hR hL hf)
    (mul_le_mul_of_nonneg_left (partial_le R s q₃ B) (by norm_num)))
  simp only [partialMass,tested,← scan_mul,← scan_add]
  exact scan_mono fun _ _ _ => small_mean D S hs hb hc hr hp hd _

theorem quart_extra_regular (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) {b : Site L → C} (he : corePart D m B = C)
    (hg : Compare (live D C c) (place s C) b Q)
    (hJ : L ≤ 2^J) (hn : window Q L ≤ 2^N) (hl : spanFactor N ≤ L) (hm : 8*m+3 ≤ L)
    (hd : 1 ≤ r / 4096 * #C) (hR : 0 < R) (hL : R ≤ L) (hδ : 0 ≤ δ)
    (h₁ : δ * quartPrice Q J N ≤ 1/4096) (h₂ : bulkRate Q R ≤ 1/4096) (i : Axis) :
    quartExtra D S m s q₃ R δ i c P ≤
      4 * δ * flow (q₃ i) univ ^ 2 + (1/64)*(#C + chargeMass s q₃ C) +
        (1/256)*δ*flow (q₃ i) C ^ 2 := by
  have h₃ := mul_le_mul_of_nonneg_left (quart_axis D S hs hb hc hr hp hu hf he hg hJ hn hl hm hd i) hδ
  have h₄ := charge_pos s q₃ C
  have h₅ := Nat.cast_nonneg (α := ℝ) #C
  have h₆ := mul_le_mul_of_nonneg_right h₁ (add_nonneg h₅ h₄)
  have h₇ := mul_le_mul_of_nonneg_right h₂ (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h₅) h₄)
  subst C
  have hx := mesh_invariant (core_isolated D hc m).2.1
  dsimp only [quartExtra]
  rw [hc]
  linarith only [h₃,h₄,h₅,h₆,h₇,quart_tested D S hs hb hx hr hp hu hf hg hd hR hL,
    mul_nonneg hδ (sq_nonneg (flow (q₃ i) (corePart D m B)))]

end Mott.Wind.Resolvent
