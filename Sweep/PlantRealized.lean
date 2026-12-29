module

public import Sweep.BlockScreen
public import Sweep.OrbitLane

/-! # Physical realization for the short-arc bound at arbitrary total time -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}


variable [Fintype τ] [NeZero (3*H)]

def Atlas.Layout.stackTest (ℓ : Layout H) (g : Garden H L) (h : Weeks k l₀ m)
    (cal : Calendar (Fin (k+1) × τ) m d) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (G G' : Programme τ (M+1) R b₀ k₀ j)
    (θ : ℝ) (bag : Finset (Film (Site L) K n m)) (b : Fin (k+1)) (X : Point) :=
  X ∈ ℓ.blocks → h.pass cal b hk hL (g.scene X).window
    (fun z => G.passes (g.scene X).lens (tolerance ℓ.K) ℓ.a θ z ∧
      G'.passes (g.scene X).lens (tolerance ℓ.K) ℓ.a θ z) bag

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}

include ha in
theorem plant_realized {D : Calendar τ l₀ d} (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hA : A₀ = ℓ.stackTest g h B.cal B.two B.large (hu.plan.run α)
      (hu.plan.run ((reflectTime N M).trans α)) θ B.bag) :
    ∃ (B₀ B₁ : Stack B.Mark (Fin (k+1)) ((k+1)*p) N M H), ∃ e P,
      Stack.Realized B₀ B₁ e ℓ A₀ (B.chart.profile (0,0)) (fun c => turn (B.contacts.replace c π))
        C S ε P (Lane.initial k N M) := by
  have hf := B.framed h hcal
  have hx (b X) (ha : ℓ.useful (A₀ b) X) := accepted ha
  obtain ⟨w,hw⟩ := B.block_screens h α g (A₀ := A₀) hcal hu (by
    intro b X h₁
    have h' := hx _ _ h₁
    rw [hA] at h'
    obtain ⟨z,hz,ha,_⟩ := h' h₁.1
    exact ⟨z,hz,ha⟩)
  obtain ⟨v,hv⟩ := B.block_screens h ((reflectTime N M).trans α) g (A₀ := A₀) hcal hu (by
    intro b X h₁
    have h' := hx _ _ h₁
    rw [hA] at h'
    obtain ⟨z,hz,_,ha⟩ := h' h₁.1
    exact ⟨z,hz,ha⟩)
  let ξ := Lane.next k (turn π)
  obtain ⟨P,hP,hs⟩ := Stack.book_pins hc hb (B.plant_twin h α ha g w ξ v)
    (B.block_season h α ha g w ξ hf hu hz hc.rows hh hw)
    (B.block_season h _ ha g v ξ⁻¹ hf hu hz hc.rows hh hv)
  refine ⟨_,_,_,P,hP,B.plant_different h α ha g w ξ _ _,B.passage h α ha g w hf hz ?_,
    hs,hz,fun _ => rfl,fun i => B.plant_home h α ha g w ξ i,?_,?_,?_,?_⟩
  · intro b x hx
    have he := (hw b _ hx).2.1 _ (g.middle (hz _ hx.1))
    rwa [wrap_coords] at he
  · intro c i
    exact B.cyclic_return α ha.follows c (by rw [hcal]; exact h.ordered D α ho) i
  · intro i
    refine ⟨rfl,?_⟩
    change (Lane.view (Lane.join (0 : Fin (k+1)) i)).1.val = 0
    rw [Lane.view_join]; rfl
  · intro c
    have he : StrictMono (fun i => B.cal.layer (Lane.order k α i)) := by
      rw [hcal]; exact h.ordered D α ho
    rw [B.turn_layers ha.follows,Lane.products _ _ _ _ he]
    exact Lane.vehicle_section _ _ _ _
  rintro z v ⟨c,rfl⟩
  exact Lane.vehicle_tags (B.panel ha.follows) α c (turn π) z

end Book
end Mott
