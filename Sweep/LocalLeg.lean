module

public import Sweep.LocalWire

/-! # Local comparison of the physical and virtual sections away from a swap -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}
variable {t : β → Site L} {δ k : ℕ}

variable {K : ℕ} {D' : Switches ι α} {P' : Finset α}

structure NearAlignment (D : Switches ι α) (E : Switches ι β) (Z : Fin p ↪ α) (W : Fin p ↪ β)
    (σ : Toss ι → Wiring p) (u : Toss ι → α → Fin p) (v : Toss ι → β → Fin p)
    (s : α → Site L) (t : β → Site L) (c : Toss ι) (δ : ℕ) (o : Site L) (K : ℕ) : Prop where
  physical : SectionMap D Z σ u
  virtual : SectionMap E W σ v
  distinct : ∀ i, u c (D.left i) ≠ u c (D.right i)
  actual : ∀ x, separation (s (Z (u c x))) (s x) ≤ δ
  unfolded : ∀ z, separation (s (Z (v c z))) (t z) ≤ δ
  start : ∀ i, t (W i) = s (Z i)
  step : shortAt E t o K δ

namespace NearAlignment
variable (h : NearAlignment D E Z W σ u v s t c δ o K)
include h

omit [Fintype α] [Fintype β] in
theorem common (he : u c x = v c z) : separation (t z) (s x) ≤ δ+δ := by
  refine (sep_triangle _ (s (Z (u c x))) _).trans (Nat.add_le_add ?_ (h.actual x))
  rw [he,sep_symm]
  exact h.unfolded _

omit [Fintype β] in
theorem cell (hb : D.Built) (he : shortAt D s o K 1) (hk : R+4*δ+2 ≤ K)
    (hf : constantHere D (mesh (D.run c) P) s o (R+4*δ+2) f)
    (hz : separation o (t z) ≤ R+δ+δ) :
    SectionMap.solid D u P c f (v c z) := by
  intro x hx
  apply he.dye hf hb rfl (by omega)
  have hl := (sep_triangle o (t z) (s x)).trans (Nat.add_le_add hz (h.common hx))
  omega

omit [Fintype α] [Fintype β] in
theorem input_dist (hg : E.Built) (hi : InputOf E i z) (hj : InputOf E i w)
    (hz : separation o (t z)+δ ≤ K) :
    separation (t z) (t w) ≤ δ+δ := by
  obtain ⟨b,hh⟩ := same_entry hg hi hj c
  have h₁ := h.step c z (.inl (by omega))
  have h₂ := sep_triangle o (t z) (t (E.run c z))
  refine (sep_triangle _ (t (E.run c z)) _).trans (Nat.add_le_add h₁ ?_)
  rw [← hh,sep_symm]
  exact h.step _ _ (.inr (by rw [hh]; omega))

theorem dye (hb : D.Built) (hg : E.Built) (he : shortAt D s o K 1) (hk : R+4*δ+2 ≤ K)
    (hf : constantHere D (mesh (D.run c) P) s o (R+4*δ+2) f)
    (hz : separation o (t z) ≤ R) :
    DyeAt E (relay Z v c (mesh (D.run c) P)) c (fun w => f (Z (v c w))) z := by
  refine h.physical.painted h.virtual h.distinct
    (h.cell hb he hk hf (by omega)) (h.cell hb he hk hf ?_) (fun i w hi hj => h.cell hb he hk hf ?_)
  · have ht := h.step c ((E.run c).symm z) (.inr (by rw [apply_symm_apply]; omega))
    rw [apply_symm_apply,sep_symm] at ht
    have hu := sep_triangle o (t z) (t ((E.run c).symm z))
    omega
  have ht := h.input_dist hg hi hj (by omega)
  have hu := sep_triangle o (t z) (t w)
  omega

omit [Fintype β] in
theorem section_value (hb : D.Built) (he : shortAt D s o K 1) (hk : R+4*δ+2 ≤ K)
    (hf : constantHere D (mesh (D.run c) P) s o (R+4*δ+2) f)
    (hx : x ∈ mesh (D.run c) P) (hx' : separation o (s x) ≤ R) :
    f x = f (Z (u c x)) := by
  have ht : separation o (t (W (u c x))) ≤ R+δ+δ := by
    rw [h.start]
    have hw := h.actual x
    rw [sep_symm] at hw
    have hh := sep_triangle o (s x) (s (Z (u c x)))
    omega
  have hv := h.cell hb he hk hf ht
  rw [h.virtual.origin] at hv
  exact h.physical.shade hv (mem_mesh.mp ((h.physical.start_mem rfl x).mpr hx))
    (h.physical.trail _ _)

end NearAlignment

end Mott.Wind.Resolvent
