module

public import Sweep.BypassShell

/-! # Repair of the two punctures at a controlled radius -/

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


def offsetRange (H r : ℕ) := reserve H r + r
def shellRange (H r : ℕ) := reserve H (offsetRange H r)
def repairedRange (H r R : ℕ) := 5*shellRange H r + R

theorem repair [NeZero L] (hb : D.Built) (hc : mesh (D.run c) P = B)
    (he : oneExit D B s) (hs : Crowded s J)
    (ha : ∀ o, farBoth p₁ p₂ H o → closeAgreement D B s m r R o)
    (hw : width (shellRange H r) ≤ L) (hm : width (shellRange H r)^3 * J ≤ M)
    (h₀ : m ≤ M) (hl : 2*scope M r ≤ L) (o : Site L) :
    closeAgreement D B s M (offsetRange H r) (repairedRange H r R) o := by
  have h₁ : 2*(4*H+2) ≤ L := by
    unfold width shellRange offsetRange reserve at hw; omega
  obtain ⟨l,hl'⟩ := anchors_exist he ha
  obtain ⟨v,hv,ho⟩ := find_vacant o p₁ p₂ r h₁
  have hi := hl'.large hb hc he hv hl
  have hd := (hl' v (far_coord (hv 0))).2.1
  refine ⟨l v,hi,(sep_triangle _ v _).trans (Nat.add_le_add ho hd),?_⟩
  intro x hx hnear f hf
  obtain ⟨k,hk,hu,hv'⟩ := find_shell o p₁ p₂ H (offsetRange H r)
  have hK : separation o v ≤ shellRange H r := ho.trans (by
    unfold shellRange offsetRange reserve; omega)
  have hR : shellRange H r+1 ≤ repairedRange H r R := by
    unfold repairedRange shellRange reserve; omega
  symm
  refine shell_inside hb hc he hs hw hm hu hR hf ?_ hx (hnear.trans hk)
  intro z hz hd'
  exact hl'.join hv hK hf (core_nested D B h₀ hz) (hd'.le.trans hu)
    (hv' (s z) hd'.ge (by omega))

end Mott.Wind.Resolvent
