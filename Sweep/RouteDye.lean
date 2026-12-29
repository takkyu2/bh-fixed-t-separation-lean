module

public import Sweep.WireBrief
public import Sweep.IsleRadius
public import Sweep.MarkHigh

/-! # Indicators constant along all surviving edges at interior points -/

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

def constantHere (D : Switches ι α) (B : Finset α) (s : α → Site L)
    (o : Site L) (R : ℕ) (f : α → ℝ) :=
  ∀ w x, x ∈ B → D.run w x ∈ B → separation o (s x) ≤ R → f (D.run w x) = f x

omit [Fintype α] in
theorem same_entry (hb : D.Built) (hx : InputOf D i x) (hy : InputOf D i y) (c : Toss ι) :
    ∃ w, D.run w y = D.run c x := by
  obtain ⟨_,_,h⟩ := hb.pair i
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ⟨c,rfl⟩
  · exact ⟨fun i => !(c i),by rw [h.right,h.left]; cases c i <;> simp⟩
  · exact ⟨fun i => !(c i),by rw [h.left,h.right]; cases c i <;> simp⟩
  exact ⟨c,rfl⟩

theorem constantHere.dye (h : constantHere D B s o (R+2) f) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (he : Embedded D s q₃) (hx : separation o (s x) ≤ R) :
    DyeAt D P c f x := by
  intro hl
  have ht : x ∈ B := hc ▸ mem_mesh.mpr hl
  have hv := (closed hc _).mpr ht
  have h₁ := h c x ht hv (by omega)
  have hn : separation o (s (D.run c x)) ≤ R+1 :=
    (sep_triangle _ (s x) _).trans (Nat.add_le_add hx (he.1 _ _))
  have hy (w : Toss ι) (y : α) (hh : D.run w y = x ∨ D.run w y = D.run c x) :
      separation o (s y) ≤ R+2 := by
    change _ ≤ R+1+1
    refine (sep_triangle _ (s (D.run w y)) _).trans (Nat.add_le_add ?_
      ((sep_symm _ _).trans_le (he.1 w y)))
    rcases hh with e|e <;> rw [e] <;> omega
  refine ⟨h₁,?_,?_⟩
  · have hh := h c ((D.run c).symm x) ((closed hc _).mp (by simpa using ht))
      (by simpa using ht) (hy _ _ (.inl (apply_symm_apply _ _)))
    rwa [apply_symm_apply,eq_comm] at hh
  intro i y hi hj hl'
  obtain ⟨w,hw⟩ := same_entry hb hi hj c
  have hh := h w y (hc ▸ mem_mesh.mpr hl') (by rwa [hw]) (hy _ _ (.inr hw))
  rw [hw] at hh
  exact hh.symm.trans h₁

theorem isle_constant (hb : D.Built) (hc : mesh (D.run c) P = B)
    (s : α → Site L) (o : Site L) (R : ℕ) (x : α) :
    constantHere D B s o R (fun y => flag (y ∈ isle D B x)) :=
  fun w _ hx hy _ => congrArg flag (propext (isle_walk D hb hc w hx hy x))

def agreement (D : Switches ι α) (B : Finset α) (s : α → Site L)
    (M r R : ℕ) (o : Site L) :=
  ∃ x ∈ corePart D M B, separation o (s x) ≤ r ∧
    ∀ y ∈ corePart D M B, separation o (s y) ≤ r+1 →
      ∀ f, constantHere D B s o R f → f x = f y

end Mott.Wind.Resolvent
