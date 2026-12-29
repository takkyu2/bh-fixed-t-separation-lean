module

public import Sweep.Plant

/-! # A regular spatial boundary is crossed by a physical nearest-neighbor leg -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}

open Cylinder
omit [NeZero p] [NeZero (3*H)] [DecidableEq τ] [NeZero L] in
theorem boundary_step (hz : ℓ.zoned L) {Q A : Point → Prop} (hq : Stack.observed ℓ A Q)
    {x y : Site L} (he : y ∈ (cubicGraph L).hood x)
    (hn : ¬(Q (parent H (coords x)) ↔ Q (parent H (coords y)))) :
    Near 1 (parent H (coords x)) (parent H (coords y)) ∧
      ℓ.useful A (parent H (coords x)) ∧ ℓ.useful A (parent H (coords y)) := by
  by_cases hx : Q (parent H (coords x))
  · have hy := fun hy => hn (iff_of_true hx hy)
    have hu := close_box ℓ.width (coords_near ((hz _ (hq.1 _ hx)).inner ℓ.width) he) ℓ.width
    exact ⟨hu,hq.2 _ _ hx hy hu⟩
  have hy := by_contra (fun hy => hn (iff_of_false hx hy))
  have hu := close_box ℓ.width (coords_near ((hz _ (hq.1 _ hy)).inner ℓ.width)
    ((cubicGraph L).flip he)) ℓ.width
  exact ⟨hu.symm,(hq.2 _ _ hy hx hu).symm⟩

omit [NeZero p] [NeZero (3*H)] [DecidableEq τ] [NeZero L] [NeZero K] in
theorem elapse (b : Fin (k+1)) (X : Point) :
    Within (k+1) 1 (b.val,X) ((finRotate _ b).val,X) := by
  refine ⟨b.isLt,(finRotate _ b).isLt,Near.refl _ _,?_⟩
  cases b using Fin.lastCases with
  | last => simp
  | cast i => rw [rotate_mid]; exact .inl ⟨by simp; omega,by simp⟩

omit [NeZero (3*H)] [NeZero L] in
theorem plant_clock (z : Stamp N M) (b : Fin (k+1)) (u : Fin p) (c : Toss B.Mark) (X : Point) :
    Within (k+1) 1 (b.val,X)
      ((Lane.view (Lane.vehicle (B.panel ha.follows) α c (turn π) (z,Lane.join b u)).2).1.val,X) := by
  rw [B.drive ha c α,seamOnly]
  split
  · rw [Lane.next_apply,Lane.view_join]; exact elapse b X
  rw [Perm.one_apply,Lane.view_join]
  exact Within.refl _ b.isLt

omit [NeZero (3*H)] in
theorem passage (hc : B.Framed h) (hz : ℓ.zoned L)
    (hr : ∀ b x, ℓ.useful (A₀ b) (parent H (coords x)) → B.BlockSite h b x) :
    (B.plant h α ha g w (Lane.next k (turn π))).Passage ℓ A₀ := by
  constructor
  · rintro ⟨z,u⟩ v ⟨c,rfl⟩
    obtain ⟨⟨b,u⟩,rfl⟩ := finProdFinEquiv.surjective u
    change Within (k+1) 1 ((Lane.view (Lane.join b u)).1.val,_) _
    rw [Lane.view_join]
    exact B.plant_clock α ha z b u c _
  · rintro ⟨z,u⟩
    obtain ⟨⟨b,u⟩,rfl⟩ := finProdFinEquiv.surjective u
    change ℓ.useful (A₀ (Lane.view (Lane.join b u)).1)
      (parent H (coords (B.station h π (Lane.join b u)))) →
      Lane.join b u = Lane.join (Lane.view (Lane.join b u)).1
        (B.localName h π (Lane.view (Lane.join b u)).1
          (wrap L (coords (B.station h π (Lane.join b u)))))
    rw [Lane.view_join,B.station_join,wrap_coords]
    exact fun hg => congrArg (Lane.join b) (B.addr_local h hc (hr _ _ hg))
  rintro ⟨z,u⟩ v ⟨c,rfl⟩ Q
  obtain ⟨⟨b,u⟩,rfl⟩ := finProdFinEquiv.surjective u
  let R := fun x : Site L => Q (parent H (coords x))
  let v := Lane.vehicle (B.panel ha.follows) α c (turn π) (z,Lane.join b u)
  change Stack.observed ℓ (A₀ (Lane.view (Lane.join b u)).1) Q →
    ¬(R (B.station h π (Lane.join b u)) ↔ R (B.station h π v.2)) →
    Near 1 (parent H (coords (B.station h π (Lane.join b u)))) (parent H (coords (B.station h π v.2)))
  rw [Lane.view_join,B.station_join]
  intro hq hn
  have hv : B.Vigil h b R := fun _ _ he ht =>
    ⟨hr _ _ (boundary_step hz hq he ht).2.1,hr _ _ (boundary_step hz hq he ht).2.2⟩
  exact (boundary_step hz hq (B.vigil_drive h hc ha c α z u hv hn) hn).1

end Book
end Mott
