module

public import Sweep.GateClock

/-! # Passage inside a translated patch disjoint from the two changed outlets -/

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


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


variable {a₁ a₂ : Fin p}
  {V : Toss B.Mark → Port ((k+1)*p) N M → Fin p}

variable {o : Site L} {U δ : ℕ}

omit [NeZero (3*H)] in
theorem swapped_passage (hc : B.Framed h) (hz : ℓ.zoned L)
    (hr : ∀ b x, ℓ.useful (A₀ b) (district H off x) → B.BlockSite h b x)
    (hs : Surround ℓ (district H off) o U R T)
    (he : ∀ d z, separation (B.stops h π z) (B.stops h π ((B.engine ha α).run d z)) ≤ δ)
    (hf : farBoth (B.stops h π (Lane.initial k N M a₁))
      (B.stops h π (Lane.initial k N M a₂)) (T+δ) o) :
    (B.swappedStack h α ha g off w a₁ a₂).Passage ℓ A₀ := by
  have hp := B.shifted_passage h α ha g off w hc hz hr
  let G := B.swappedStack h α ha g off w a₁ a₂
  let G₀ := B.shiftedStack h α ha g off w (Lane.next k (turn π))
  refine ⟨?_,hp.listed,?_⟩
  · rintro z v ⟨c,rfl⟩
    have hh := hp.clock z (G₀.machine.run c z) ⟨c,rfl⟩
    have heq : G.tag (G.machine.run c z).2 = G₀.tag (G₀.machine.run c z).2 :=
      (Lane.vehicle_tags (B.panel ha.follows) α c (swap a₁ a₂ * turn π) z).trans
        (Lane.vehicle_tags (B.panel ha.follows) α c (turn π) z).symm
    change Cylinder.Within _ _ (G.node z) ((G.tag (G.machine.run c z).2).val,G.region z)
    rw [heq]
    exact hh
  rintro z v ⟨c,rfl⟩ Q hq hn
  have near (v) (hv : Q (G.region v)) : separation o (B.stops h π v) ≤ T :=
    hs.outer _ (hq.1 _ hv)
  have ht : separation o (B.stops h π z) ≤ T ∨
      separation o (B.stops h π (G.machine.run c z)) ≤ T := by
    by_cases h₁ : Q (G.region z)
    · exact .inl (near _ h₁)
    exact .inr (near _ (by_contra fun h₂ => hn (iff_of_false h₁ h₂)))
  have h₁ := remote_step (D' := G.machine) he (B.swapped_run h α ha g off w a₁ a₂) hf c z ht
  exact hp.barrier z (G.machine.run c z) ⟨c,h₁.symm⟩ Q hq hn

end Book
end Mott
