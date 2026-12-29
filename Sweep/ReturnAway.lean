module

public import Sweep.ReturnSwap

/-! # A transposition remains remote on the matched row section -/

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


omit [Fintype α] in
theorem farBoth.weaken {r R : ℕ} {u₁ u₂ : Site L} (h : farBoth u₁ u₂ R o) (hr : r ≤ R) :
    farBoth u₁ u₂ r o :=
  ⟨hr.trans_lt h.1,hr.trans_lt h.2⟩

omit [Fintype α] in
theorem remote_step (hh : ∀ d x, separation (s x) (s (D.run d x)) ≤ k)
    (he : ∀ d, D'.run d = swap x y * D.run d) (hf : farBoth (s x) (s y) (K+k) o)
    (w : Toss ι) (z : α) (hz : separation o (s z) ≤ K ∨ separation o (s (D'.run w z)) ≤ K) :
    D'.run w z = D.run w z := by
  have away (a : α) (ha : separation o (s a) ≤ K+k) : a ≠ x ∧ a ≠ y :=
    ⟨fun eq => hf.1.not_ge (eq ▸ ha),fun eq => hf.2.not_ge (eq ▸ ha)⟩
  rcases hz with hz|hz
  · have ht := away _ ((sep_triangle _ (s z) _).trans (Nat.add_le_add hz (hh w z)))
    rw [he,Perm.mul_apply,swap_apply_of_ne_of_ne ht.1 ht.2]
  have ht := away _ (hz.trans (Nat.le_add_right _ k))
  have h₁ : swap x y (D'.run w z) = D.run w z := by rw [he,Perm.mul_apply]; simp
  rwa [swap_apply_of_ne_of_ne ht.1 ht.2] at h₁

omit [Fintype α] in
theorem remote_short (hh : ∀ d x, separation (s x) (s (D.run d x)) ≤ k)
    (he : ∀ d, D'.run d = swap x y * D.run d) (hf : farBoth (s x) (s y) (K+k) o) :
    shortAt D' s o K k := by
  intro w z hz
  rw [remote_step hh he hf w z hz]
  exact hh _ _

namespace AlignedAt
variable (h : AlignedAt D E Z W σ u v s t c δ)
include h

omit [Fintype α] [Fintype β] in
theorem approach (he : Embedded D s q₃) (x : α) :
    separation (s (Z (outlet D σ u c x))) (s x) ≤ 2*δ+2 := by
  let a := u c ((D.run c).symm x)
  let y := Z (σ c a)
  have near (z : α) (hz : u c ((D.run c).symm z) = a) :
      separation (s (Z a)) (s z) ≤ δ+1 := by
    refine (sep_triangle _ (s ((D.run c).symm z)) _).trans (Nat.add_le_add ?_ ?_)
    · rw [← hz]; exact h.actual _
    simpa using he.1 c ((D.run c).symm z)
  have hy := near y (Z.injective ((h.physical.trail c _).unique (h.physical.cross c a).2))
  rw [sep_symm] at hy
  exact (sep_triangle (s y) (s (Z a)) (s x)).trans
    ((Nat.add_le_add hy (near x rfl)).trans (by omega))

def exclusion (δ K : ℕ) := K + 3*δ + 3

omit [Fintype α] [Fintype β] in
theorem remote_labels (he : Embedded D s q₃)
    (hf : farBoth (s x) (s y) (exclusion δ K) o) :
    farBoth (s (Z (outlet D σ u c x))) (s (Z (outlet D σ u c y))) (K+δ+1) o := by
  have far {a} (ha : exclusion δ K < separation o (s a)) :
      K+δ+1 < separation o (s (Z (outlet D σ u c a))) := by
    have ht := h.approach he a
    have hh := sep_triangle o (s (Z (outlet D σ u c a))) (s a)
    unfold exclusion at ha; omega
  exact ⟨far hf.1,far hf.2⟩

end AlignedAt

end Mott.Wind.Resolvent
