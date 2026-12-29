module

public import Sweep.TagPack
public import Mott.Coefficient

/-! # Exact disintegration into a cycle kernel and a shifted canonical charge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

def observable (H : LabelKernel S N) (k : ℕ) :=
  (∑ σ : Wiring N, insertedTrace H σ * countLength σ k) / N.factorial

def field (k : ℕ) (β h : ℝ) := Real.exp (β * (1/2+h) * k)

def excursion (k : ℕ) (B : Matrix S S ℝ) (t : ℝ) (z : Film S K n m) :=
  run (run (fun d : Draw S K => tag k B t (input d))) z

theorem mesh_cycle (hn : N = k+1+p) (hp : p ≤ K)
    (B : Matrix S S ℝ) (h w : ℝ) (n m : ℕ) :
    observable (mesh N (m+1) (n+1) h w B) (k+1) =
      field (k+1) ((m+1:ℕ)*w) h *
      ∑ z : Film S K n m, pinned (period K n m B h (w / (n+1:ℕ))) p z *
        cut (excursion (k+1) B (w / (n+1:ℕ)) z) (turn S (k+1)) := by
  have hh : Fintype.card (Fin N) = k+1+p := by simpa using hn
  let H := mesh N (m+1) (n+1) h w B
  unfold observable
  conv_lhs => rhs; rw [← Fintype.card_fin N]
  apply cycle_sum (fun σ => insertedTrace H σ) hh
  intro e
  dsimp only [H]
  rw [seam_trace,hybrid_mesh,joined_smul,join_block (micro_preserves K B h _)
    (hybrid_symmetric _ _ _ _ _) (project_hybrid hp _ _ _ _)]
  rfl

theorem pinned_charge (hn : Fintype.card S = k+p)
    (B : Matrix S S ℝ) (h t : ℝ) (z : Film S K n m) :
    pinned (period K n m B h t) p z = closedW B h t z * flag (excess z = -(k:ℤ)) := by
  have he : excess z = -(k:ℤ) ↔ ∑ x, initial z x = p := by
    rw [excess,← Nat.cast_sum,hn]; omega
  change (if ∑ x, initial z x = p then closedW B h t z else 0) = _
  simp only [flag,he,mul_ite,mul_one,mul_zero]

end Mott.Tags

