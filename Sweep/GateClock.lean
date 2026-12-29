module

public import Sweep.GateSwap

/-! # Timetable for every pair of swapped return outlets -/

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

def swappedStack (a₁ a₂ : Fin p) :=
  B.shiftedStack h α ha g off w (Lane.next k (swap a₁ a₂ * turn π))

omit [NeZero (3*H)] in
theorem swapped_run (a₁ a₂ : Fin p) (d : Toss B.Mark) :
    (B.swappedStack h α ha g off w a₁ a₂).machine.run d =
      @swap (Port ((k+1)*p) N M) (fun i j => propDecidable (i = j))
        (Lane.initial k N M a₁) (Lane.initial k N M a₂) * (B.engine ha α).run d :=
  Lane.vehicle_exchange _ _ _ _ _ _

omit [NeZero (3*H)] in
theorem swapped_time (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (a₁ a₂ : Fin p) :
    Stack.Timetable (B.swappedStack h α ha g off w a₁ a₂) (Lane.initial k N M)
      (crossed (fun c => turn (B.contacts.replace c π)) a₁ a₂) := by
  have he := B.shifted_time h α ha g off w hcal ho
  refine ⟨?_,he.start_pos,?_,rfl⟩
  · rintro z v ⟨c,rfl⟩
    exact Lane.vehicle_tags (B.panel ha.follows) α c _ z
  intro c i
  let F := B.panel ha.follows
  have ht := he.period c i
  change (Lane.vehicle F α c (turn π) ^ _) _ = _ at ht
  rw [Lane.return_label,Perm.mul_apply] at ht
  change (Lane.vehicle F α c (swap a₁ a₂ * turn π) ^ _) _ = _
  rw [Lane.return_label,mul_assoc,Perm.mul_apply,Perm.mul_apply,
    (Lane.initial k N M).injective ht]
  rfl

omit [NeZero (3*H)] in
theorem swapped_trail (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hV : SectionMap (B.engine ha α) (Lane.initial k N M)
      (fun c => turn (B.contacts.replace c π)) V)
    (a₁ a₂ : Fin p) :
    ∀ c z, ∃ l < week (k+1) N M,
      ((B.swappedStack h α ha g off w a₁ a₂).machine.run c ^ l)
        (Lane.initial k N M (V c z)) = z := by
  obtain ⟨v,hv,ht⟩ := (B.swapped_time h α ha g off w hcal ho a₁ a₂).section_map
  let G := B.swappedStack h α ha g off w a₁ a₂
  have hx := hV.rewire (D' := G.machine) (B.swapped_run h α ha g off w a₁ a₂)
  intro c z
  rw [(Lane.initial k N M).injective ((hx.trail c z).unique (hv.trail c z))]
  exact ht _ _

end Book
end Mott
