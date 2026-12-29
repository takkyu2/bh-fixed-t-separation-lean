module

public import Sweep.SpotSplit

/-! # Selecting one center with all three failure probabilities under control -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain Scene Scene.Trial Weighted
open scoped Fin.NatCast
variable {L b k j l R : ℕ} [NeZero L] [NeZero b]
  {T c d e z : ℝ} {u v : Site L} {Ω : Type} {P : Weighted Ω}

variable {A : Ω → Canvas L} {I : Axis → ℕ → Ω → Site L → ℝ}

variable {h : ℕ} {δ ε : ℝ} {r : Site L → ℕ}

open Patch Wind.Resolvent
variable {M : ℕ} [NeZero M] {H : Ω → Site L → ℕ} {f : Ω → Site L → ℝ}


def risk (b h : ℕ) (δ T c z e : ℝ) :=
  (width (9*b):ℝ)^3 * (8*c/h) +
    ((width (reach b h):ℝ)^3 * ((8*c+z)/T) + (width (reach b h):ℝ)^3 * (e/δ^2))

omit [NeZero b] in
theorem select_center
    (hb : M ≤ L) (hw : width (reach b h) ≤ M)
    (hh : 0 < h) (hd : 0 < δ) (ht : 0 < T)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (he : 0 ≤ e)
    (ha : ∀ x ∈ P.dom, (A x).sound)
    (hs : ∀ v, separation 0 v ≤ 9*M →
      P.eval (fun x => (A x).difficulty (H x) v) ≤ 8*c)
    (hu : ∀ v, separation 0 v ≤ 9*M → P.eval (fun x => (A x).spread v) ≤ 8*c)
    (hf : ∀ v, separation 0 v ≤ 9*M → P.eval (fun x => |(A x).F v|) ≤ z)
    (hl : ∀ v, separation 0 v ≤ 3*M →
      (areaLaw M v).eval (fun u => P.eval (fun x => (A x).localCost T u)) ≤ e) :
    ∃ u : Site L, separation 0 u ≤ 6*M ∧
      P.event (fun x => ¬(A x).clean (H x) u b h δ T) ≤ risk b h δ T c z e := by
  let Q := areaLaw M (0:Site L)
  let f := fun u => P.event (fun x => ¬(A x).clean (H x) u b h δ T)
  have hQ : Q.total = 1 := area_total _
  have h₀ : Q.dom.Nonempty := by
    by_contra! h
    simp [Weighted.total,h] at hQ
  obtain ⟨u,hx,hf'⟩ := exists_min_image Q.dom f h₀
  refine ⟨u,area_support hb hx,(eval_lower Q hQ hf').trans
    ((Q.eval_mono (fun v _ => fail_split P A H v b h δ T)).trans ?_)⟩
  rw [eval_add,eval_add]
  have h₁ : width (9*b) ≤ L := by unfold width at hw ⊢; unfold reach at hw; omega
  have h₂ : reach b h ≤ 3*M := by unfold width at hw; omega
  refine add_le_add (across h₁ (by positivity) (by positivity) ?_ ?_)
    (add_le_add (across (hw.trans hb) ht (by positivity) ?_ ?_)
      (across (hw.trans hb) (by positivity) he ?_ ?_))
  · exact fun x _ v => Nat.cast_nonneg _
  · exact fun v hv => area_tame hb (hv.trans (by unfold reach at h₂; omega)) hs
  · exact fun x _ v => (A x).sizeAt_nn v
  · refine fun v hv => area_tame hb (hv.trans h₂) fun w hw' => ?_
    simp only [Canvas.sizeAt,eval_add]
    exact add_le_add (hu w hw') (hf w hw')
  · exact fun x hx v => clipped_nonneg (ha x hx).1 _ _ _ _
  exact fun v hv => hl v (hv.trans h₂)

end Mott.Spatial
