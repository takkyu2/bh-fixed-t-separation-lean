module

public import Sweep.GatePassage
public import Sweep.GateMake

/-! # A simultaneous event for all short-loop removals with a fixed return exchange -/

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

open Cylinder
def gateReady (ℓ : Layout H) (T : ℕ) (a₁ a₂ : Fin p) (c : Toss B.Mark) :=
  ∃ (A₀ : Fin (k+1) → Point → Prop) (w : Fin (k+1) → Point → τ → Chime (3*H)),
    (∀ b x, ℓ.useful (A₀ b) (district H off x) → B.BlockSite h b x) ∧
    33*ℓ.B ≤ H ∧ 0 < M ∧ k+1 ≤ ℓ.b^ℓ.n ∧ canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad A₀) ∧
    (B.swappedStack h α ha g off w a₁ a₂).regular ℓ A₀ T c

omit [NeZero (3*H)] in
theorem gate_crop (he : B.gateReady h α ha g off ℓ T a₁ a₂ c)
    (hl : l ≤ ℓ.d) (hn : ℓ.n ≤ l) (i : ℓ.Index l) :
    B.gateReady h α ha g off (ℓ.crop hn i) T a₁ a₂ c := by
  obtain ⟨A₀,w,hr,hH,hm,ht,hc,hf⟩ := he
  refine ⟨fun j => ℓ.useful (A₀ j),w,fun _ _ hx => hr _ _ (accepted hx),hH,hm,ht,?_,?_⟩
  · intro X hx
    exact Layout.prune (hc.chain ℓ.base_pos ht le_rfl ℓ.height (crop_nodes hl hn i hx)) ℓ.height
  intro P hP X hx
  exact intact_inherit (fun _ _ h j hj hA => h j hj (accepted hA)) (hf P hP _ (crop_nodes hl hn i hx))

variable [Fintype τ]

theorem gate_establish (a₁ a₂ : Fin p) (hcal : B.cal = h.book D)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M T)
    (hy : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad
      (shiftedTest ℓ h g off B.cal B.two B.large (hu.plan.run α)
        (hu.plan.run ((reflectTime N M).trans α)) θ B.bag))) :
    (fair B.Mark).law.event (fun c => ¬B.gateReady h α ha g off ℓ T a₁ a₂ c) ≤ roofLoss ℓ ε := by
  obtain ⟨w,hr,he⟩ := B.gate_make h α ha g off a₁ a₂ hcal hu hz hc hb hh rfl ht hy hd
  have hw : 33*ℓ.B ≤ H := by
    have := hc.rows.inside
    have h₁ := hc.duration
    have h₂ : ℓ.B ≤ (C+S)*ℓ.B := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine le_trans ((fair B.Mark).law.event_mono ?_) he
  intro c _ hn h'
  exact hn ⟨_,w,hr,hw,by have := hc.duration; omega,ht,hy,h'⟩

end Book
end Mott
