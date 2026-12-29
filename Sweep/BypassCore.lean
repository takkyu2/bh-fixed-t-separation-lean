module

public import Sweep.BypassSeal

/-! # Components and local trajectories using only short edges -/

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


theorem oneExit.radius {z : α} (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hf : oneExit D B s) (hx : x ∈ B) (hz : z ∈ isle D B x) :
    separation (s x) (s z) ≤ #(isle D B x) := by
  let d := fun y => separation (s x) (s y)
  have hd : d x = 0 := sep_self _
  have he : range (d z) ⊆ (isle D B x).image d := by
    intro n hn
    have h := mem_range.mp hn
    by_contra hn'
    have hu (y) (hy : y ∈ isle D B x) : d y ≠ n := fun e =>
      hn' (mem_image.mpr ⟨y,hy,e⟩)
    let A := (isle D B x).filter fun y => d y ≤ n
    have ha : sealedPart D B A := by
      refine seal_short hb hf ((filter_subset _ _).trans (filter_subset _ _)) ?_
      intro w y hy hv hs
      have hw := isle_walk D hb hc w hy hv x
      simp only [A,mem_filter,hw]
      refine and_congr_right fun hy' => ?_
      have h₁ : d (D.run w y) ≤ d y + 1 :=
        (sep_triangle _ (s y) _).trans (Nat.add_le_add_left (hs) _)
      have h₂ : d y ≤ d (D.run w y) + 1 :=
        (sep_triangle _ (s (D.run w y)) _).trans
          (Nat.add_le_add_left ((sep_symm _ _).trans_le (hs)) _)
      have hh := hu _ hy'
      have hj := hu _ (hw.mpr hy')
      omega
    have hx' : x ∈ A := mem_filter.mpr ⟨at_isle D hx,by simp [hd]⟩
    exact (not_le_of_gt h) (mem_filter.mp (((mem_filter.mp hz).2 A ha).mpr hx')).2
  exact (card_range _).symm.trans_le ((card_le_card he).trans card_image_le)


def shortHere (D : Switches ι α) (B : Finset α) (s : α → Site L)
    (o : Site L) (R : ℕ) (f : α → ℝ) :=
  ∀ w x, x ∈ B → D.run w x ∈ B → separation o (s x) ≤ R →
    separation (s x) (s (D.run w x)) ≤ 1 → f (D.run w x) = f x

def closeAgreement (D : Switches ι α) (B : Finset α) (s : α → Site L)
    (M r R : ℕ) (o : Site L) :=
  ∃ x ∈ corePart D M B, separation o (s x) ≤ r ∧
    ∀ y ∈ corePart D M B, separation o (s y) ≤ r+1 →
      ∀ f, shortHere D B s o R f → f x = f y

theorem access_short (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hq : 2 ≤ Q) (hi : Isolated D B C c) (x : C) (o : Site L) (R : ℕ) :
    shortHere D B s o R
      (fun y => flag (access D c Q (vicinityAt (place s C) o (R+1)) x y)) := by
  intro w y hy hz ht hs
  refine congrArg flag (propext ?_)
  have ha := sealed_step D hb hc (hi.all_settings hb hc) w hy hz
  have hr : separation o (s (D.run w y)) ≤ R+1 :=
    (sep_triangle _ (s y) _).trans (Nat.add_le_add ht hs)
  have hc' := mesh_invariant hi.2.1
  constructor
  · rintro ⟨hz',h⟩
    have hd := step_fare hb hc' (x := ⟨y,ha.mp hz'⟩) (y := ⟨_,hz'⟩) hq w rfl
    rw [add_comm] at hd
    exact ⟨ha.mp hz',Relation.ReflTransGen.tail h ⟨mem_vicinityAt.mpr (Nat.le_succ_of_le ht),hd⟩⟩
  rintro ⟨hy',h⟩
  have hd := step_fare hb hc' (x := ⟨y,hy'⟩) (y := ⟨_,ha.mpr hy'⟩) hq w rfl
  exact ⟨ha.mpr hy',Relation.ReflTransGen.tail h ⟨mem_vicinityAt.mpr hr,hd⟩⟩

theorem short_path (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hq : 2 ≤ Q) (hi : Isolated D B C c) (x y : C)
    (ha : ∀ f, shortHere D B s o R f → f y = f x) :
    Sweep.Chain.Connected (live D C c) Q (vicinityAt (place s C) o (R+1)) x y := by
  have hh := ha _ (access_short hb hc hq hi x o R)
  have ht : access D c Q (vicinityAt (place s C) o (R+1)) x x :=
    ⟨x.property,.refl⟩
  rw [flag_one ht] at hh
  by_contra hu
  rw [flag_zero (fun h => by obtain ⟨_,he⟩ := h; exact hu he)] at hh
  exact zero_ne_one hh

end Mott.Wind.Resolvent
