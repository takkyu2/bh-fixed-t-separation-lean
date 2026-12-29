module

public import Sweep.ShiftCenter
public import Sweep.StripCharts

/-! # The physical clock in coordinates translated by any torus displacement -/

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
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


def shiftedStack : Stack B.Mark (Fin (k+1)) ((k+1)*p) N M H where
  machine := (Lane.level (B.panel ha.follows) α).machine ξ
  clock := (Lane.level (B.panel ha.follows) α).clocked ξ
  tag u := (Lane.view u).1
  name b x := Lane.join b (B.localName h π b (wrap L x + off))
  home _ u := coords (B.station h π u - off)
  time b X := w b X ∘ α
  pick b X := B.observe α b (Wind.sceneAt g off X)
  assign b x := congrArg Prod.fst (Lane.view_join b (B.localName h π b (wrap L x + off)))

omit [NeZero (3*H)] in
theorem shifted_different (ℓ : Layout H) (A₀ : Fin (k+1) → Point → Prop) :
    (B.shiftedStack h α ha g off w ξ).Different ℓ A₀ := by
  intro i j hn X _ Y _ z hz hz'
  exact hn ((B.observed_group α (F := Wind.sceneAt g off X) hz).symm.trans
    (B.observed_group α (F := Wind.sceneAt g off Y) hz'))

omit [NeZero (3*H)] in
theorem shifted_time {D : Calendar τ l₀ d} (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i)))) :
    Stack.Timetable (B.shiftedStack h α ha g off w (Lane.next k (turn π)))
      (Lane.initial k N M) (fun c => turn (B.contacts.replace c π)) := by
  refine ⟨?_,?_,?_,rfl⟩
  · rintro z v ⟨c,rfl⟩
    exact Lane.vehicle_tags (B.panel ha.follows) α c (turn π) z
  · intro i
    refine ⟨rfl,?_⟩
    change (Lane.view (Lane.join (0 : Fin (k+1)) i)).1.val = 0
    rw [Lane.view_join]; rfl
  intro c i
  exact B.cyclic_return α ha.follows c (by rw [hcal]; exact h.ordered D α ho) i

omit [NeZero (3*H)] [NeZero p] [DecidableEq τ] in
theorem local_vigil (hz : ℓ.zoned L)
    (hr : ∀ b x, ℓ.useful (A₀ b) (district H off x) → B.BlockSite h b x)
    {Q : Point → Prop} (hq : Stack.observed ℓ (A₀ b) Q) :
    B.Vigil h b (fun x => Q (district H off x)) := by
  intro x y he ht
  exact ⟨hr _ _ (boundary_step hz hq (offset_step off he) ht).2.1,
    hr _ _ (boundary_step hz hq (offset_step off he) ht).2.2⟩

omit [NeZero (3*H)] in
theorem shifted_passage (hc : B.Framed h) (hz : ℓ.zoned L)
    (hr : ∀ b x, ℓ.useful (A₀ b) (district H off x) → B.BlockSite h b x) :
    (B.shiftedStack h α ha g off w (Lane.next k (turn π))).Passage ℓ A₀ := by
  constructor
  · rintro ⟨z,u⟩ v ⟨c,rfl⟩
    obtain ⟨⟨b,u⟩,rfl⟩ := finProdFinEquiv.surjective u
    change Cylinder.Within (k+1) 1 ((Lane.view (Lane.join b u)).1.val,_) _
    rw [Lane.view_join]
    exact B.plant_clock α ha z b u c _
  · rintro ⟨z,u⟩
    obtain ⟨⟨b,u⟩,rfl⟩ := finProdFinEquiv.surjective u
    change ℓ.useful (A₀ (Lane.view (Lane.join b u)).1)
      (district H off (B.station h π (Lane.join b u))) →
      Lane.join b u = Lane.join (Lane.view (Lane.join b u)).1
        (B.localName h π (Lane.view (Lane.join b u)).1
          (wrap L (coords (B.station h π (Lane.join b u) - off)) + off))
    rw [Lane.view_join,B.station_join,wrap_coords,sub_add_cancel]
    exact fun hg => congrArg (Lane.join b) (B.addr_local h hc (hr _ _ hg))
  rintro ⟨z,u⟩ v ⟨c,rfl⟩ Q
  obtain ⟨⟨b,u⟩,rfl⟩ := finProdFinEquiv.surjective u
  let R := fun x => Q (district H off x)
  let v := Lane.vehicle (B.panel ha.follows) α c (turn π) (z,Lane.join b u)
  change Stack.observed ℓ (A₀ (Lane.view (Lane.join b u)).1) Q →
    ¬(R (B.station h π (Lane.join b u)) ↔ R (B.station h π v.2)) →
    Near 1 (district H off (B.station h π (Lane.join b u))) (district H off (B.station h π v.2))
  rw [Lane.view_join,B.station_join]
  intro hq hn
  have hv := B.local_vigil h off hz hr hq
  exact (boundary_step hz hq (offset_step off (B.vigil_drive h hc ha c α z u hv hn)) hn).1

end Book
end Mott
