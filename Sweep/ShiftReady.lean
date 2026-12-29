module

public import Sweep.ShiftRisk

/-! # A high probability translated box valid for every selection of the short loops -/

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


open Cylinder Stack
variable [Fintype τ] {D : Calendar τ l₀ d} {c : Toss B.Mark}

def established (ℓ : Layout H) (T : ℕ) (c : Toss B.Mark) :=
  ∃ (A₀ : Fin (k+1) → Point → Prop) (w : Fin (k+1) → Point → τ → Chime (3*H)),
    (∀ b x, ℓ.useful (A₀ b) (district H off x) → B.BlockSite h b x) ∧
    ∀ P, Brief ((B.engine ha α).run c) P T →
      (B.shiftedStack h α ha g off w (Lane.next k (turn π))).planted ℓ A₀ P c

theorem establish (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M T)
    (hy : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad
      (shiftedTest ℓ h g off B.cal B.two B.large (hu.plan.run α)
        (hu.plan.run ((reflectTime N M).trans α)) θ B.bag))) :
    (fair B.Mark).law.event (fun c => ¬B.established h α ha g off ℓ T c) ≤ roofLoss ℓ ε := by
  obtain ⟨w,hr,he⟩ := B.shifted_make h α ha g off hcal hu hz hc hb hh rfl ht hy hd
  have hw : 33*ℓ.B ≤ H := by
    have := hc.rows.inside
    have h₁ := hc.duration
    have h₂ : ℓ.B ≤ (C+S)*ℓ.B := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine le_trans ((fair B.Mark).law.event_mono ?_) he
  intro c _ hn h'
  exact hn ⟨_,w,hr,fun P hP =>
    ⟨B.shifted_passage h α ha g off w (B.framed h hcal) hz hr,
      (B.shifted_time h α ha g off w hcal ho).tags,hw,by have := hc.duration; omega,
      ht,hy,h' P hP⟩⟩

omit [Fintype τ] [NeZero (3*H)] in
theorem established_vigil {x : Site L} (hz : ℓ.zoned L)
    (hs : Stack.ample ℓ (district H off x))
    (he : B.established h α ha g off ℓ T c) (b : Fin (k+1)) :
    ∃ Q, B.Vigil h b Q ∧ Q x ∧ ∀ y, Q y → separation x y ≤ inRadius ℓ := by
  obtain ⟨A₀,w,hr,hg⟩ := he
  have hh := hg univ (fun z hn => (hn ⟨z,mem_univ _,.rfl⟩).elim)
  obtain ⟨Q,hq,hx,hu⟩ := hh.fence hs b
  exact ⟨_,B.local_vigil h off hz hr hq,hx,fun y hy =>
    district_span off ℓ.width ((hu _ hy).mono (by omega))⟩

end Book
end Mott
