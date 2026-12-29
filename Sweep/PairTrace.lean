module

public import Sweep.PairSeam

/-! # The joint tag trace at fixed background charge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

variable {q : ℕ}

def offDiag (H : LabelKernel S N) (k : ℕ) :=
  (∑ σ : Wiring N, insertedTrace H σ * (countLength σ k * (countLength σ k - (k:ℝ)))) / N.factorial

theorem mesh_twice (hn : N = k+1+(k+1)+p) (hp : p ≤ K)
    (B : Matrix S S ℝ) (h w : ℝ) (n m : ℕ) :
    offDiag (mesh N (m+1) (n+1) h w B) (k+1) =
      field (k+1+(k+1)) ((m+1:ℕ)*w) h *
      ∑ z : Film S K n m, pinned (period K n m B h (w / (n+1:ℕ))) p z *
        cut (excursion (k+1+(k+1)) B (w / (n+1:ℕ)) z) (pairTurn S (k+1)) := by
  have hh : Fintype.card (Fin N) = k+1+(k+1+p) :=
    (Fintype.card_fin N).trans (hn.trans (add_assoc _ _ _))
  let H := mesh N (m+1) (n+1) h w B
  unfold offDiag
  conv_lhs => rhs; rw [← Fintype.card_fin N]
  apply twice_sum (fun σ => insertedTrace H σ) hh rfl
  intro e d
  dsimp only [H]
  rw [twice_trace,hybrid_mesh,joined_smul,join_block (micro_preserves K B h _)
    (hybrid_symmetric _ _ _ _ _) (project_hybrid hp _ _ _ _)]
  rfl

end Mott.Tags

