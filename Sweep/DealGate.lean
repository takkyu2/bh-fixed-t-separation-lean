module

public import Sweep.RelayBand
public import Sweep.DealRank

/-! # Recovering all possible one-step transitions from the realized step and paired inputs -/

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


def Mate (D : Switches ι X) (x z : X) :=
  x = z ∨ ∃ i, (x = D.left i ∧ z = D.right i) ∨ (x = D.right i ∧ z = D.left i)

theorem mate_step (hd : D.Built) (c : Toss ι) : MayStep D x z ↔
    ∃ a, Mate D x a ∧ D.run c a = z := by
  constructor
  · rintro ⟨w,rfl⟩
    by_cases he : ∃ i, x = D.left i ∨ x = D.right i
    · obtain ⟨i,he⟩ := he
      obtain ⟨a,b,hg⟩ := hd.pair i
      by_cases h : c i = w i
      · refine ⟨x,.inl rfl,?_⟩
        rcases he with rfl | rfl
        · rw [hg.left,hg.left,h]
        rw [hg.right,hg.right,h]
      rcases he with rfl | rfl
      · refine ⟨_,.inr ⟨i,.inl ⟨rfl,rfl⟩⟩,?_⟩
        rw [hg.right,hg.left]
        cases h₁ : c i <;> cases h₂ : w i <;> simp_all only [not_true_eq_false,Bool.false_eq_true,
          ↓reduceIte]
      refine ⟨_,.inr ⟨i,.inr ⟨rfl,rfl⟩⟩,?_⟩
      rw [hg.left,hg.right]
      cases h₁ : c i <;> cases h₂ : w i <;> simp_all only [not_true_eq_false,Bool.false_eq_true,
        ↓reduceIte]
    exact ⟨x,.inl rfl,hd.other _ (fun i h => he ⟨i,.inl h⟩)
      (fun i h => he ⟨i,.inr h⟩) _ _⟩
  rintro ⟨a,ha,rfl⟩
  rcases ha with rfl | ⟨i,h⟩
  · exact ⟨c,rfl⟩
  obtain ⟨a,b,hg⟩ := hd.pair i
  refine ⟨fun _ => !(c i),?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [hg.left,hg.right]; cases c i <;> rfl
  rw [hg.right,hg.left]; cases c i <;> rfl

theorem same_options {F : Switches ι X} {e : Toss ι} (hd : D.Built) (hf : F.Built)
    (hr : D.run c = F.run e) (hl : D.left = F.left) (hu : D.right = F.right) :
    MayStep D x z ↔ MayStep F x z := by
  rw [mate_step hd c,mate_step hf e]
  simp only [Mate,hr,hl,hu]

end Mott.Spatial
