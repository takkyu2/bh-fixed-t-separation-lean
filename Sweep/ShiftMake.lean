module

public import Sweep.ShiftPlant

/-! # Simultaneous forward and reverse tests for all bands of a translated clock -/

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


variable [Fintype τ]
open Cylinder

def shiftedTest (ℓ : Layout H) (h : Weeks k l₀ m) (g : Garden H L) (off : Site L)
    (cal : Calendar (Fin (k+1) × τ) m d) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (G G' : Programme τ (M+1) R b₀ k₀ j) (θ : ℝ)
    (bag : Finset (Film (Site L) K n m)) (b : Fin (k+1)) :=
  examined ℓ g off h cal hk hL b G G' θ bag

theorem shifted_make {D : Calendar τ l₀ d} (hcal : B.cal = h.book D)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hA : A₀ = shiftedTest ℓ h g off B.cal B.two B.large (hu.plan.run α)
      (hu.plan.run ((reflectTime N M).trans α)) θ B.bag)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hy : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad A₀))
    (hd : Stack.roomy ℓ (k+1) M T) :
    ∃ w, (∀ b x, ℓ.useful (A₀ b) (district H off x) → B.BlockSite h b x) ∧
      (fair B.Mark).law.event (fun c =>
        ¬(B.shiftedStack h α ha g off w (Lane.next k (turn π))).regular ℓ A₀ T c) ≤
        Stack.roofLoss ℓ ε := by
  have hf := B.framed h hcal
  have hx (b X) (ha : ℓ.useful (A₀ b) X) := accepted ha
  have h₁ (b) := B.stage_screens h b α g off (A := A₀ b) hcal hu (by
    intro X hp
    have h' := hx _ _ hp
    rw [hA] at h'
    obtain ⟨z,hz,ha,_⟩ := h' hp.1
    exact ⟨z,hz,ha⟩)
  choose w hw using h₁
  have h₂ (b) := B.stage_screens h b ((reflectTime N M).trans α) g off (A := A₀ b) hcal hu (by
    intro X hp
    have h' := hx _ _ hp
    rw [hA] at h'
    obtain ⟨z,hz,_,ha⟩ := h' hp.1
    exact ⟨z,hz,ha⟩)
  choose v hv using h₂
  let ξ := Lane.next k (turn π)
  let F := B.shiftedStack h α ha g off w ξ
  let F' := B.shiftedStack h ((reflectTime N M).trans α) ha g off v ξ⁻¹
  obtain ⟨P,hP,_⟩ := Stack.book_pins (B₀ := F) (B₁ := F') (A₀ := A₀) hc hb
    (fun b => B.stage_pair h b α ha g off (w b) ξ (v b))
    (fun b => B.stage_season h b α ha g off (w b) ξ hc.positive le_rfl hf hu hz hc.rows hh (hw b))
    (fun b => B.stage_season h b _ ha g off (v b) ξ⁻¹ hc.positive le_rfl hf hu hz hc.rows hh (hv b))
  refine ⟨w,?_,hP.roof (B.shifted_different h α ha g off w ξ _ _) ht hy hd⟩
  intro b x hr
  have he := (hw b _ hr).2.1 _ (Wind.local_window (g := g) (δ := off) (hz _ hr.1))
  rwa [wrap_coords,sub_add_cancel] at he

end Book
end Mott
