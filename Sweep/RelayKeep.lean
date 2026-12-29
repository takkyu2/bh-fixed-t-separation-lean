module

public import Sweep.RelayLoop

/-! # Transporting short loops, their cardinality and their means -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain
variable {X Y : Type} {R : X → Y → Prop} {x z : X} {y w : Y}
  {A B : Finset X} {A' B' : Finset Y} {n m k : ℕ}

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
  {D : Switches ι X} {E : Switches κ Y} {c : Toss ι} {d : Toss κ}
  {p : X → ℕ} {q : Y → ℕ}

variable [Fintype X] [Fintype Y]


theorem Relay.small (h : Relay D E c d p q n R) (e : R x y)
    (hk : p x + k ≤ n) (ha : #(loop (D.run c) x) ≤ k) :
    FullOn R (loop (D.run c) x) (loop (E.run d) y) ∧
    FullOn (Flip R) (loop (E.run d) y) (loop (D.run c) x) := by
  have hs (a) (h₁ : a ∈ loop (D.run c) x) := (h.left.span h₁).trans
    ((Nat.add_le_add_left ha _).trans hk)
  rw [← h.loop_eq e hs]
  refine ⟨fun a h₁ => ?_,fun _ hb => thru_mem.mp hb⟩
  obtain ⟨b,hb⟩ := h.here _ (hs a h₁)
  exact ⟨b,(h.pair.thru_iff hb).mpr h₁,hb⟩

theorem Relay.carry (h : Relay D E c d p q n R) (e : R x y)
    (hk : p x + k ≤ n) (ha : #(loop (D.run c) x) ≤ k) :
    #(loop (E.run d) y) ≤ k :=
  (h.pair.card (h.small e hk ha).1 (h.small e hk ha).2).symm.trans_le ha

theorem Relay.lasting (h : Relay D E c d p q n R) (hk : m+k ≤ n) :
    Alike p m R (Wind.Resolvent.lasting (D.run c) k) (Wind.Resolvent.lasting (E.run d) k) := by
  intro a b e ha
  have hb := (h.height e).symm.trans_le ha
  rw [mem_lasting,mem_lasting,← not_le,← not_le]
  exact not_congr ⟨h.carry e (by omega),h.flip.carry e (by omega)⟩

theorem Relay.onLoop (h : Relay D E c d p q n R) (e : R x y)
    (hk : p x + k ≤ n) (ha : #(loop (D.run c) x) ≤ k)
    {u : X → ℝ} {v : Y → ℝ} (hu : ∀ ⦃a b⦄, R a b → u a = v b) :
    Spatial.onLoop (D.run c) u x = Spatial.onLoop (E.run d) v y := by
  obtain ⟨he,hf⟩ := h.small e hk ha
  rw [Spatial.onLoop,Spatial.onLoop,h.pair.card he hf,h.pair.sum he hf (f := u)
    (g := v) (fun _ _ _ _ r => hu r)]

end Mott.Spatial
