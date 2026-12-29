module

public import Sweep.QuartExtra

/-! # The fourth moment cost on exceptional and empty components -/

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


theorem quart_extra_exception (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hm : 8*m+3 ≤ L) (R : ℝ) (hδ : 0 ≤ δ) (hd : δ ≤ 1) (i : Axis) :
    quartExtra D S m s q₃ R δ i c P ≤
      4 * δ * flow (q₃ i) univ ^ 2 + 300000 * worst r (univ : Finset α) := by
  let C := corePart D m B
  let U := worst r (univ : Finset α)
  have hw := universal_pos hp (univ : Finset α)
  have ht := mesh_invariant (core_isolated D hc m).2.1
  have h₀ (q : α → ℝ) (hq : ∀ z, |q z| ≤ 1) : kernelEnergy D S C q ≤ U := by
    have hh := energy_worst D S hs hb ht hr hp (by linarith) hq
    have hz : (#C:ℝ) ≤ #(univ : Finset α) := Nat.cast_le.mpr (card_le_univ _)
    refine hh.trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    exact mul_le_mul_of_nonneg_right hz (by positivity)
  have h₁ : tested R s q₃ (kernelEnergy D S C) ≤ 48018 * U :=
    le_trans (scan_mono fun j k e => h₀ _ (modeR_size s (fun x => (hf.2 j c x).1) k e))
      (scan_const L R hw)
  have h₂ := mark_worst D S hs hb hr hp hu c P (q := q₃ i) (fun x => (hf.2 i c x).1) m
  rw [primitive_zero (closed (skipped_closed D m c P)) (primitive_skipped D hb hf hm i c P)] at h₂
  have h₃ := h₀ (q₃ i) (fun x => (hf.2 i c x).1)
  have h₄ := mul_le_of_le_one_left hw hd
  dsimp only [quartExtra,quartCost]
  rw [hc]
  linarith only [mul_le_mul_of_nonneg_left h₂ hδ,mul_le_mul_of_nonneg_left h₃ hδ,h₁,hw,h₄]

theorem quart_extra_empty (hc : mesh (D.run c) P = B)
    (hb : D.Built) (hf : Embedded D s q₃) (hm : 8*m+3 ≤ L)
    (he : corePart D m B = ∅) (R : ℝ) (δ : ℝ) (i : Axis) :
    quartExtra D S m s q₃ R δ i c P = 0 := by
  have h₁ := primitive_zero (isolated_rest D hc (core_isolated D hc m)).2.1
    (primitive_outside D hb hc hf hm i)
  rw [he,sdiff_empty] at h₁
  simp [quartExtra,quartCost,account,hc,he,h₁,kernelEnergy,tested,scan]

end Mott.Wind.Resolvent
