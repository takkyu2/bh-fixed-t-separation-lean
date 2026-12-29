module

public import Sweep.RelayKeep

/-! # A small closed component maps to a closed set on another board -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain
variable {X Y : Type} {R : X → Y → Prop} {x z : X} {y w : Y}
  {A B : Finset X} {A' B' : Finset Y} {n m k : ℕ}

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
  {D : Switches ι X} {E : Switches κ Y} {c : Toss ι} {d : Toss κ}
  {p : X → ℕ} {q : Y → ℕ}

variable [Fintype X] [Fintype Y]

variable {P : Finset X} {P' : Finset Y} {l : ℕ}


theorem Relay.sealed (h : Relay D E c d p q n R) (hd : D.Built) (he : E.Built)
    (ha : Wind.Resolvent.mesh (D.run c) P = B) (hs : sealedPart D B A)
    (hb : Alike p k R B B') (hk : k ≤ n) (ht : ∀ z ∈ A, p z < k) :
    sealedPart E B' (thru R A) := by
  have hh (w) (hw : w ∈ thru R A) : q w < k := by
    obtain ⟨z,hz,r⟩ := thru_mem.mp hw
    exact (h.height r).symm.trans_lt (ht z hz)
  refine sealed_of_step E he ?_ ?_
  · intro w hw
    obtain ⟨z,hz,r⟩ := thru_mem.mp hw
    exact (hb r (ht z hz).le).mp ((hs c (mesh_invariant (closed ha))).1 hz)
  intro v y hy hw
  by_cases hu : y ∈ thru R A ∨ E.run v y ∈ thru R A
  · have hf := h.right v y
    have hx : q y ≤ k ∧ q (E.run v y) ≤ k := by
      rcases hu with hu|hu <;> have := hh _ hu <;> omega
    obtain ⟨x,r⟩ := h.there y (hx.1.trans hk)
    obtain ⟨z,s⟩ := h.there _ (hx.2.trans hk)
    obtain ⟨u,hu⟩ := (h.may r s).mpr ⟨v,rfl⟩
    rw [h.pair.thru_iff s,h.pair.thru_iff r,← hu]
    exact sealed_step D hd ha hs u ((hb r ((h.height r).trans_le hx.1)).mpr hy)
      (hu.symm ▸ (hb s ((h.height s).trans_le hx.2)).mpr hw)
  exact iff_of_false (fun a => hu (.inr a)) (fun a => hu (.inl a))

def Tight (D : Switches ι X) (c : Toss ι) (p : X → ℕ) :=
  ∀ ⦃A : Finset X⦄, Wind.Resolvent.mesh (D.run c) A = A →
    ∀ ⦃x z⦄, x ∈ A → z ∈ isle D A x → p z ≤ p x + #(isle D A x)

theorem tight_at {L : ℕ} {s : X → Site L} {v : Axis → X → ℝ} (hd : D.Built)
    (hf : Embedded D s v) (c : Toss ι) (u : Site L) :
    Tight D c (fun x => separation u (s x)) := by
  intro A ha x z hx hz
  exact (sep_triangle u (s x) (s z)).trans
    (Nat.add_le_add_left (isle_radius D hd ha hf hx hz) _)

omit [Fintype X] in
theorem gentle_at {L : ℕ} {s : X → Site L} {v : Axis → X → ℝ}
    (hf : Embedded D s v) (u : Site L) :
    Gentle D (fun x => separation u (s x)) := by
  intro a x
  exact ⟨(sep_triangle _ (s x) _).trans (Nat.add_le_add_left (hf.1 a x) _),
    (sep_triangle _ (s (D.run a x)) _).trans
      (Nat.add_le_add_left ((sep_symm _ _).trans_le (hf.1 a x)) _)⟩

end Mott.Spatial
