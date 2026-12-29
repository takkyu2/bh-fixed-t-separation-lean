module

public import Sweep.EscapePay

/-! # First distant point beyond a given marked arc -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




def targets (f : Perm α) (P : Finset α) (s : α → Site L) (t : ℕ) (x : α) :=
  univ.filter fun z => z ∉ shard f P x ∧ t^2+1 ≤ separation (s z) (s x)

def reachableFar (f : Perm α) (P : Finset α) (s : α → Site L) (t : ℕ) (x : α) :=
  x ∈ mesh f (targets f P s t x)

def chosenFar (f : Perm α) (P : Finset α) (s : α → Site L) (t : ℕ) (x z : α) :=
  let V := targets f P s t x
  z ∈ V ∧ nextPin f (insert x V) x = z

omit [NeZero L] in
theorem chosen_mem (h : chosenFar f P s t x z) :
    z ∈ loop f x ∧ z ∉ shard f P x ∧ t^2+1 ≤ separation (s z) (s x) :=
  ⟨mem_loop.mpr (h.2 ▸ next_same f (insert x (targets f P s t x)) x),(mem_filter.mp h.1).2⟩

theorem shard_before (hx : x ∈ P) (hz : z ∉ shard f P x) :
    shard f P x ⊆ shard f {x,z} x := by
  intro y hy
  have he := mem_shard.mp hy
  clear hy
  rw [mem_shard]
  induction he with
  | start => exact .start (by simp)
  | @pass y hy hn ih =>
    apply ih.pass
    intro hu
    rcases mem_insert.mp hu with h|h
    · exact hn (h ▸ hx)
    exact hz ((mem_singleton.mp h) ▸ mem_shard.mpr (hy.pass hn))

omit [NeZero L] in
theorem chosen_transfer (hx : x ∈ P) (h : chosenFar f P s t x z)
    (he : ∀ y ∈ loop (swap x z * f) x, (swap x z * f) y = (swap x z * g) y) :
    chosenFar g P s t x z ∧ shard f P x = shard g P x := by
  let V := targets f P s t x
  have hv : nextPin f (insert x V) x = z := h.2
  have h₁ : loop (swap x z * f) x = shard f (insert x V) x :=
    close_loop (mem_insert_self _ _) hv
  have ha (u) (hu : u ∈ shard f (insert x V) x) : f u = g u :=
    (swap x z).injective (he u (h₁.symm ▸ hu))
  have hs : shard f P x = shard g P x := by
    apply shard_same
    intro u hu
    apply ha
    rw [shard_pair (mem_insert_self _ _),hv]
    exact shard_before hx (chosen_mem h).2.1 hu
  have ht : targets f P s t x = targets g P s t x := by unfold targets; rw [hs]
  refine ⟨?_,hs⟩
  unfold chosenFar
  rw [← ht]
  refine ⟨h.1,(next_arrival g (mem_insert_self x V)).unique ?_⟩
  have h₂ : Arrival f (insert x V) x z := hv ▸ next_arrival f (mem_insert_self _ _)
  have h₃ : g.symm z = f.symm z := by
    apply g.injective
    rw [apply_symm_apply,← ha _ (mem_shard.mpr h₂.2),apply_symm_apply]
  exact ⟨h₂.1,h₃.symm ▸ (h₂.2.transfer fun u hu => ha u (mem_shard.mpr hu))⟩

end Mott.Wind.Resolvent
