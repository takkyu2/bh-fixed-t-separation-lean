module

public import Sweep.DealGate
public import Sweep.MarkFilm
public import Mott.Align

/-! # Reading a realized circuit with no further swaps -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent

open Spatial
variable [NeZero p] [Fintype τ] [DecidableEq τ]


def floorSite := Resolvent.place B.chart.site (activeFilm B)
def floorStep := currents (disp B) (activeFilm B)

theorem floor_built (π : Reel p n m) : (smallCircuit B π).Built :=
  compressed_built _ (B.contacts.built _) (active_contacts B π)

theorem floor_embedded (hf : B.chart.Follows π) : Embedded (smallCircuit B π) B.floorSite B.floorStep :=
  active_embedding B hf

theorem floor_run (π : Reel p n m) (c : Toss B.Mark) :
    (smallCircuit B π).run c = reduced (dial (B.contacts.replace c π)) (activeFilm B) := by
  change reduced ((B.contacts.circuit π).run c) (activeFilm B) = _
  rw [Contacts.circuit_run]

omit [Fintype τ] [DecidableEq τ] in
theorem replace_off (π : Reel p n m) : B.contacts.replace (fun _ => false) π = π := by
  have h (x : Port p n m) : B.contacts.flip (fun _ => false) x = x := by
    revert x
    refine B.contacts.toPairs.cases_on ?_ ?_ ?_
    · intro i; rw [Pairs.flip_left]; rfl
    · intro i; rw [Pairs.flip_right]; rfl
    exact fun z hl hr => B.contacts.flip_other _ _ hl hr
  funext j i
  apply Equiv.ext
  intro a
  exact congrArg (fun z : Port p n m => π j i z.2) (h ((j,i),a))

theorem floor_off (π : Reel p n m) :
    (smallCircuit B π).run (fun _ => false) = reduced (dial π) (activeFilm B) := by
  rw [floor_run,B.replace_off]

theorem same_floor (hπ : B.chart.Follows π) (hρ : B.chart.Follows ρ)
    (c : Toss B.Mark) (he : B.contacts.replace c π = ρ) (u o : Site L) (l : ℕ) :
    Lens (smallCircuit B π) (smallCircuit B ρ) c (fun _ => false)
      B.floorSite B.floorSite B.floorStep B.floorStep u o u o l Eq := by
  have hr : (smallCircuit B π).run c = (smallCircuit B ρ).run (fun _ => false) := by
    rw [floor_run,he,floor_off]
  have h₁ := B.floor_embedded hπ
  have h₂ := B.floor_embedded hρ
  exact ⟨⟨⟨fun _ _ _ _ a b => by cases a; cases b; rfl,
    fun x _ => ⟨x,rfl⟩,fun x _ => ⟨x,rfl⟩,fun _ _ a => by cases a; rfl,
    fun _ _ _ _ a b => by cases a; cases b; rw [hr],
    fun _ _ _ _ a b => by cases a; cases b; exact same_options (B.floor_built π) (B.floor_built ρ) hr rfl rfl,
    gentle_at h₁ _,gentle_at h₂ _⟩,
    B.floor_built _,B.floor_built _,tight_at (B.floor_built _) h₁ _ _,tight_at (B.floor_built _) h₂ _ _⟩,
    fun _ _ e => by cases e; rfl,fun _ _ e i => by cases e; rfl⟩

end Mott.Book
