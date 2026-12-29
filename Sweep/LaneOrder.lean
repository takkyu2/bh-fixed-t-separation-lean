module

public import Sweep.LaneRun

/-! # Matching the active clock with the chronological physical product -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {ι τ : Type} {p k N M m : ℕ}

namespace Lane


def order (k : ℕ) (α : Stamp N M ≃ τ) :
    Fin ((k+1)*((M+1)*(N+1))) ≃ Fin (k+1) × τ :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.symm.trans α))

theorem ordered {e : Fin (k+1) × τ ↪ Fin (m+1)} {α : Stamp N M ≃ τ}
    (ha : ∀ i : Fin (k+1), StrictMono (fun u => e (i,α (finProdFinEquiv.symm u))))
    (hb : ∀ i j : Fin (k+1), i < j → ∀ x y, e (i,x) < e (j,y)) :
    StrictMono (fun i => e (order k α i)) := by
  intro a b hab
  obtain ⟨⟨i,x⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := finProdFinEquiv.surjective b
  simp only [order,trans_apply,symm_apply_apply,prodCongr_apply]
  change x.val + ((M+1)*(N+1))*i.val < y.val + ((M+1)*(N+1))*j.val at hab
  rcases lt_trichotomy i j with h|rfl|h
  · exact hb _ _ h _ _
  · exact ha i (show x < y from Fin.mk_lt_mk.mpr (by omega))
  have hh := Nat.mul_le_mul_left ((M+1)*(N+1)) (show j.val+1 ≤ i.val from h)
  rw [Nat.mul_succ] at hh
  omega

theorem products (D : Stage ι (Fin (k+1) × τ) p) (α : Stamp N M ≃ τ)
    (c : Toss ι) (e : Fin (k+1) × τ ↪ Fin (m+1))
    (ha : StrictMono (fun i => e (order k α i))) :
    cascade ((D.reindex e).stepAt c) = cascade (fun i => turn (batch D α c i)) := by
  rw [D.compress c e _ ha]
  let w := fun i : Fin (k+1) => fun y : Fin ((M+1)*(N+1)) =>
    D.stepAt c (i,α (finProdFinEquiv.symm y))
  refine (flat_cascade w).trans ?_
  apply congrArg cascade
  funext i
  exact flat_cascade (batch D α c i)

end Lane

namespace Book
variable {K d n L : ℕ} [NeZero K] [NeZero p] [DecidableEq τ]
  (B : Book (Fin (k+1) × τ) L K n m p d)
  {π : Reel p n m} (α : Stamp N M ≃ τ) (hπ : B.chart.Follows π)

theorem cyclic_return (c : Toss B.Mark)
    (ha : StrictMono (fun i => B.cal.layer (Lane.order k α i))) (a : Fin p) :
    (Lane.vehicle (B.panel hπ) α c (turn π) ^ Atlas.Stack.week (k+1) N M)
      (Lane.initial k N M a) = Lane.initial k N M (turn (B.contacts.replace c π) a) := by
  rw [Lane.return_label,B.turn_layers hπ,Lane.products _ _ _ _ ha]

end Book
end Mott
