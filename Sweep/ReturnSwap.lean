module

public import Sweep.LocalAgreement

/-! # Effect of an output exchange on an arbitrary return section -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}
variable {t : β → Site L} {δ k : ℕ}

variable {K : ℕ} {D' : Switches ι α} {P' : Finset α}


omit [Fintype α] in
theorem swap_map (Z : Fin p ↪ α) (a b l : Fin p) :
    swap (Z a) (Z b) (Z l) = Z (swap a b l) := by
  by_cases ha : l = a
  · simp [ha]
  by_cases hb : l = b
  · simp [hb]
  rw [swap_apply_of_ne_of_ne (Z.injective.ne ha) (Z.injective.ne hb),swap_apply_of_ne_of_ne ha hb]

def crossed (σ : Toss ι → Wiring p) (a b : Fin p) (c : Toss ι) : Wiring p := swap a b * σ c

theorem SectionMap.rewire (h : SectionMap D Z σ u)
    (he : ∀ d, D'.run d = swap (Z a) (Z b) * D.run d) :
    SectionMap D' Z (crossed σ a b) u := by
  constructor
  · intro d y
    rw [he]
    exact moved_arc (mem_levelSet Z a) (mem_levelSet Z b) (h.trail _ _)
  intro d l
  have ht := next_arrival (D'.run d) (mem_levelSet Z l)
  rw [he,close_next (mem_levelSet Z a) (mem_levelSet Z b) _ (mem_levelSet Z l),
    h.target,swap_map] at ht
  rw [he]
  exact ht

omit [Fintype α] [DecidableEq ι] in
theorem flip_after (g : Perm α) (x y : α) :
    FlipAt g (swap x y * g) (g.symm x) (g.symm y) := by
  constructor
  · simp
  · simp
  intro z hx hy
  exact swap_apply_of_ne_of_ne (fun e => hx ((Equiv.eq_symm_apply g).mpr e))
    (fun e => hy ((Equiv.eq_symm_apply g).mpr e))

def outlet (D : Switches ι α) (σ : Toss ι → Wiring p)
    (u : Toss ι → α → Fin p) (c : Toss ι) (x : α) := σ c (u c ((D.run c).symm x))

theorem SectionMap.routed (h : SectionMap D Z σ u) (c : Toss ι) (x y : α) (j : Fin p) :
    nextPin (swap x y * D.run c) (levelSet Z) (Z j) =
      Z (crossed σ (outlet D σ u c x) (outlet D σ u c y) c j) := by
  let l := u c ((D.run c).symm x)
  let r := u c ((D.run c).symm y)
  have ht := flip_after (D.run c) x y
  have ha : Arc (D.run c) (levelSet Z) (Z l) ((D.run c).symm x) := h.trail _ _
  have hb : Arc (D.run c) (levelSet Z) (Z r) ((D.run c).symm y) := h.trail _ _
  change _ = Z (swap (σ c l) (σ c r) (σ c j))
  by_cases he : l = r
  · have hh : #(users (D.run c) (levelSet Z) ((D.run c).symm x) ((D.run c).symm y)) ≤ 1 := by
      have hu {z} (hz : z ∈ users (D.run c) (levelSet Z) ((D.run c).symm x)
          ((D.run c).symm y)) : z = Z r := by
        rcases mem_users.mp hz with h₁|h₁
        · exact (h₁.unique ha).trans (congrArg Z he)
        exact h₁.unique hb
      exact card_le_one.mpr fun _ hu₁ _ hu₂ => (hu hu₁).trans (hu hu₂).symm
    rw [← ht.next_eq hh,h.target,he]
    simp
  by_cases hj : j = l
  · rw [hj,Marks.rerouted ht ha hb (Z.injective.ne he),h.target,swap_apply_left]
  by_cases hk : j = r
  · rw [hk,Marks.rerouted ht.swap hb ha (Z.injective.ne (Ne.symm he)),h.target,swap_apply_right]
  rw [Marks.uncrossed ht ha hb (Z.injective.ne hj) (Z.injective.ne hk),h.target,
    swap_apply_of_ne_of_ne ((σ c).injective.ne hj) ((σ c).injective.ne hk)]

end Mott.Wind.Resolvent
