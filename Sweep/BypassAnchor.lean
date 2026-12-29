module

public import Sweep.BypassCore

/-! # Large components persist past a second size threshold away from two endpoints -/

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


open Mott.Patch
variable {A₁ : Finset α} {h m n k : ℕ} {p₁ p₂ : Site L}

variable {H K : ℕ} {v₁ v₂ : Site L} {l : Site L → α}


def stableAnchors (D : Switches ι α) (B : Finset α) (s : α → Site L)
    (m r R : ℕ) (p₁ p₂ : Site L) (H : ℕ) (l : Site L → α) :=
  ∀ o, farBoth p₁ p₂ H o →
    l o ∈ corePart D m B ∧ separation o (s (l o)) ≤ r ∧
      ∀ y ∈ corePart D m B, separation o (s y) ≤ r+1 →
        ∀ f, shortHere D B s o R f → f (l o) = f y

theorem anchors_exist (he : oneExit D B s)
    (ha : ∀ o, farBoth p₁ p₂ H o → closeAgreement D B s m r R o) :
    ∃ l, stableAnchors D B s m r R p₁ p₂ H l := by
  obtain ⟨x,_⟩ := he
  let : Nonempty α := ⟨x⟩
  unfold closeAgreement at ha
  choose! a h₁ h₂ h₃ using ha
  exact ⟨a,fun y hy => ⟨h₁ y hy,h₂ y hy,h₃ y hy⟩⟩

theorem stableAnchors.step (ha : stableAnchors D B s m r R p₁ p₂ H l)
    (hy : farBoth p₁ p₂ H v₁) (hz : farBoth p₁ p₂ H v₂)
    (hd : separation v₁ v₂ ≤ 1) (hf : shortHere D B s v₁ R f) : f (l v₁) = f (l v₂) := by
  have hh := sep_triangle v₁ v₂ (s (l v₂))
  exact (ha v₁ hy).2.2 _ (ha v₂ hz).1 (by have := (ha v₂ hz).2.1; omega) _ hf

theorem far_coord {i : Axis} (h : H < ringSep (o i) (p₁ i) ∧ H < ringSep (o i) (p₂ i)) :
    farBoth p₁ p₂ H o := ⟨h.1.trans_le (Chime.ring_le _ _ _),h.2.trans_le (Chime.ring_le _ _ _)⟩

theorem remote (o : Site L) (hL : 2*k ≤ L) :
    ∃ y, separation o y = k ∧ o 1 = y 1 := by
  have hs : ∃ u : Fin L, ringSep (o 0) u = k := by
    by_cases hx : (o 0).val + k < L
    · exact ⟨⟨_,hx⟩,by unfold ringSep Nat.dist; dsimp; omega⟩
    refine ⟨⟨(o 0).val - k,by omega⟩,?_⟩
    unfold ringSep Nat.dist; dsimp; omega
  obtain ⟨u,hu⟩ := hs
  refine ⟨Function.update o 0 u,?_,by simp⟩
  change ∑ i, ringSep (o i) (Function.update o 0 u i) = k
  rw [sum_eq_single 0,Function.update_self,hu]
  · intro i _ hi; rw [Function.update_of_ne hi]; simp
  simp

theorem stableAnchors.large [NeZero L] (ha : stableAnchors D B s m r R p₁ p₂ H l)
    (hb : D.Built) (hc : mesh (D.run c) P = B) (he : oneExit D B s)
    (hv : vacant p₁ p₂ H v₁) (hL : 2*scope M r ≤ L) : l v₁ ∈ corePart D M B := by
  obtain ⟨y,hy,ht⟩ := remote v₁ hL
  have hh (t : Site L) (h : t 1 = v₁ 1) : farBoth p₁ p₂ H t :=
    far_coord (i := 1) (by rw [h]; exact hv _)
  let x := l v₁
  let F := fun z => flag (z ∈ isle D B x)
  have hz := line_eq (z := v₁) (y := y) (o := y) (f := fun u => F (l u))
    (fun t h => hh t (h 1 ht)) le_rfl
    (fun a b ha' hb' _ _ hd => ha.step ha' hb' hd (fun w u hu hu' ho _ =>
      isle_constant hb hc s a R x w u hu hu' ho))
  obtain ⟨ha',hd,_⟩ := ha v₁ (hh _ rfl)
  have hx : x ∈ B := core_subset _ _ _ ha'
  change flag (x ∈ isle D B x) = flag (l y ∈ isle D B x) at hz
  rw [flag_one (at_isle _ hx)] at hz
  have hy' : l y ∈ isle D B x := by
    by_contra hn; rw [flag_zero hn] at hz; exact one_ne_zero hz
  by_contra hn
  have ht' := (oneExit.radius hb hc he hx hy').trans (isle_card D (mem_sdiff.mpr ⟨hx,hn⟩))
  have h₁ := sep_triangle v₁ (s x) y
  have h₂ := sep_triangle (s x) (s (l y)) y
  have h₃ := (ha y (hh _ ht.symm)).2.1
  rw [sep_symm] at h₃
  change separation v₁ (s x) ≤ r at hd
  unfold scope at hy; omega

end Mott.Wind.Resolvent
