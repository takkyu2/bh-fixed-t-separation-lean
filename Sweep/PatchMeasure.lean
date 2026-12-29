module

public import Sweep.PatchTransfer

/-! # Isolated regions carry the same film measure under any graph embedding preserving the rates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  {K n m : ℕ} [NeZero K] (e : S ↪ T)
  {z : Film S K n m} {u : Film T K n m} {D : Finset S}
  {A : Matrix S S ℝ} {B : Matrix T T ℝ} {x : S} {y : T}

variable [Nonempty S] {G : Vicinity S} {H : Vicinity T}

theorem film_copy (he : Region G H e D) (K n m : ℕ) [NeZero K] :
    Copy (catalog G K n m) (catalog H K n m) (cell e m) (embed e K n m) (sheet m D) := by
  refine ⟨he.cylinder _,fun p => support_fill e p,fun q hq => ?_⟩
  obtain ⟨p,_,hp⟩ := support_preimage e hq
  exact ⟨p,hp⟩

structure Same (e : S ↪ T) (D : Finset S) (G : Vicinity S) (H : Vicinity T)
    (A : Matrix S S ℝ) (B : Matrix T T ℝ) : Prop where
  zone : Region G H e D
  small : ∀ x, A x x = 0
  large : ∀ y, B y y = 0
  rates : ∀ x ∈ D, ∀ y ∈ D, B (e x) (e y) = A x y

namespace Same
variable {e : S ↪ T} (h : Same e D G H A B)
include h

theorem evaluate (v t : ℝ)
    {f : Finset (Film S K n m) → ℝ} {g : Finset (Film T K n m) → ℝ}
    (hf : ∀ P ∈ (catalog G K n m).bags (sheet m D), g (P.map (embed e K n m)) = f P) :
    (catalog H K n m).localMean (closedW B v t) ((sheet m D).map (cell e m)) g =
      (catalog G K n m).localMean (closedW A v t) (sheet m D) f :=
  (film_copy e h.zone K n m).average (fun _ hp => price e h.small h.large h.rates hp v t) hf

theorem local_charge (K n m : ℕ) [NeZero K] (v t : ℝ) (j : Fin (m+1)) (x : S) :
    (catalog H K n m).localMean (closedW B v t) ((sheet m D).map (cell e m))
        ((catalog H K n m).atCell excess (j,e x)) =
      (catalog G K n m).localMean (closedW A v t) (sheet m D)
        ((catalog G K n m).atCell excess (j,x)) :=
  (film_copy e h.zone K n m).portion (Q := excess) (Q' := excess)
    (fun _ hp => price e h.small h.large h.rates hp v t) (excess_fill e) (j,x)

end Same
end Mott.Patch

