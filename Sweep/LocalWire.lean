module

public import Sweep.BypassChart

/-! # Propagation bounds for wires that touch a bounded patch -/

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


def shortAt (D : Switches ι α) (s : α → Site L) (o : Site L) (K k : ℕ) :=
  ∀ w x, separation o (s x) ≤ K ∨ separation o (s (D.run w x)) ≤ K →
    separation (s x) (s (D.run w x)) ≤ k

theorem shortAt.radius {a : α} (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hf : shortAt D s o K 1)
    (hm : separation o (s x) + #(isle D B x) ≤ K) (hx : x ∈ B) (hz : a ∈ isle D B x) :
    separation (s x) (s a) ≤ #(isle D B x) := by
  let d := fun y => separation (s x) (s y)
  have hd : d x = 0 := sep_self _
  by_contra! hr
  change #(isle D B x) < d a at hr
  have he : range (#(isle D B x)+1) ⊆ (isle D B x).image d := by
    intro n hn
    have h := mem_range.mp hn
    by_contra hn'
    have hu (y) (hy : y ∈ isle D B x) : d y ≠ n := fun e =>
      hn' (mem_image.mpr ⟨y,hy,e⟩)
    let A := (isle D B x).filter fun y => d y ≤ n
    have ha : sealedPart D B A := by
      refine sealed_of_step D hb ((filter_subset _ _).trans (filter_subset _ _)) ?_
      intro w y hy hv
      have hw := isle_walk D hb hc w hy hv x
      simp only [A,mem_filter,hw]
      refine and_congr_right fun hy' => ?_
      by_cases hp : d y ≤ n ∨ d (D.run w y) ≤ n
      swap
      · omega
      have near {u : α} (hu : d u ≤ n) : separation o (s u) ≤ K :=
        (sep_triangle _ (s x) _).trans
          ((Nat.add_le_add_left (hu.trans (by omega : n ≤ #(isle D B x))) _).trans hm)
      have hs := hf w y (hp.imp near near)
      have h₁ : d (D.run w y) ≤ d y + 1 :=
        (sep_triangle _ (s y) _).trans (Nat.add_le_add_left hs _)
      have h₂ : d y ≤ d (D.run w y) + 1 :=
        (sep_triangle _ (s (D.run w y)) _).trans
          (Nat.add_le_add_left ((sep_symm _ _).trans_le hs) _)
      have hh := hu _ hy'
      have hj := hu _ (hw.mpr hy')
      omega
    have hx' : x ∈ A := mem_filter.mpr ⟨at_isle D hx,by simp [hd]⟩
    exact (not_le_of_gt (by omega : n < d a)) (mem_filter.mp (((mem_filter.mp hz).2 A ha).mpr hx')).2
  exact Nat.not_succ_le_self _ ((card_range _).symm.trans_le ((card_le_card he).trans card_image_le))

theorem shortAt.dye (h : constantHere D B s o (R+2) f) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (he : shortAt D s o K 1)
    (hr : R+1 ≤ K) (hx : separation o (s x) ≤ R) :
    DyeAt D P c f x := by
  intro hl
  have ht : x ∈ B := hc ▸ mem_mesh.mpr hl
  have hv := (closed hc _).mpr ht
  have h₁ := h c x ht hv (by omega)
  have hn : separation o (s (D.run c x)) ≤ R+1 :=
    (sep_triangle _ (s x) _).trans (Nat.add_le_add hx (he _ _ (.inl (by omega))))
  have hy (w : Toss ι) (y : α) (hh : D.run w y = x ∨ D.run w y = D.run c x) :
      separation o (s y) ≤ R+2 := by
    have hs : separation o (s (D.run w y)) ≤ R+1 := by
      rcases hh with e|e <;> rw [e] <;> omega
    change _ ≤ R+1+1
    refine (sep_triangle _ (s (D.run w y)) _).trans (Nat.add_le_add ?_
      ((sep_symm _ _).trans_le (he w y (.inr (hs.trans hr)))))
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

end Mott.Wind.Resolvent
