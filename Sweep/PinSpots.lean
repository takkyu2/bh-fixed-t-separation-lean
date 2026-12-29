module

public import Sweep.PinView

/-! # Canonical mesh identities retaining both root locations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K q : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

def atSite (x : S) (i : Fin N) (a : Config S N) := flag (a i = x)

def atSites (x y : S) (i j : Fin N) (a : Config S N) := atSite x i a * atSite y j a

def pinTwo (x y : S) (k : ℕ) (a : Config S (k+1+(k+1))) :=
  atSites x y (finSumFinEquiv (.inl (0 : Fin (k+1))))
    (finSumFinEquiv (.inr (0 : Fin (k+1)))) a

omit [Fintype S] [DecidableEq S] in
theorem pin_at (x y : S) (a b : Config S (k+1)) :
    pinTwo x y k (bundle S finSumFinEquiv (a,b)) = flag (a 0 = x) * flag (b 0 = y) := by
  simp only [pinTwo,atSites,atSite,bundle_at,Sum.elim_inl,Sum.elim_inr]

def spot (x : S) (H : LabelKernel S N) (j : ℕ) :=
  (∑ σ : Wiring N, oneRoot j (fun τ i => view H τ (atSite x i)) σ) / N.factorial

def spots (x y : S) (H : LabelKernel S N) (j : ℕ) :=
  (∑ σ : Wiring N, twoRoots j (fun τ i l => view H τ (atSites x y i l)) σ) / N.factorial

theorem spot_eq (x : S) (hn : N = k+1+p) (hp : p ≤ K)
    (B : Matrix S S ℝ) (h w : ℝ) (n m : ℕ) :
    spot x (mesh N (m+1) (n+1) h w B) (k+1) =
      field (k+1) ((m+1:ℕ)*w) h *
      ∑ z : Film S K n m, pinned (period K n m B h (w / (n+1:ℕ))) p z *
        visit (excursion (k+1) B (w / (n+1:ℕ)) z) (turn S (k+1)) (atSite x 0) := by
  have hh : Fintype.card (Fin N) = k+1+p := by simpa using hn
  let H := mesh N (m+1) (n+1) h w B
  unfold spot
  conv_lhs => rhs; rw [← Fintype.card_fin N]
  apply one_sum (fun σ i => view H σ (atSite x i)) hh
  intro e
  refine Eq.trans (view_eq H e (seamPerm e) (turn S _) _ (atSite x 0)
    (by intros; simp [atSite]) (bundle_seam e)) ?_
  dsimp only [H]
  rw [hybrid_mesh,inspect_smul,inspect_block (micro_preserves K B h _)
    (hybrid_symmetric _ _ _ _ _) (project_hybrid hp _ _ _ _)]
  rfl

theorem spots_eq (x y : S) (hn : N = k+1+(k+1)+p) (hp : p ≤ K)
    (B : Matrix S S ℝ) (h w : ℝ) (n m : ℕ) :
    spots x y (mesh N (m+1) (n+1) h w B) (k+1) =
      field (k+1+(k+1)) ((m+1:ℕ)*w) h *
      ∑ z : Film S K n m, pinned (period K n m B h (w / (n+1:ℕ))) p z *
        visit (excursion (k+1+(k+1)) B (w / (n+1:ℕ)) z) (pairTurn S (k+1)) (pinTwo x y k) := by
  have hh : Fintype.card (Fin N) = k+1+(k+1+p) :=
    (Fintype.card_fin N).trans (hn.trans (add_assoc _ _ _))
  let H := mesh N (m+1) (n+1) h w B
  unfold spots
  conv_lhs => rhs; rw [← Fintype.card_fin N]
  apply two_sum (fun σ i l => view H σ (atSites x y i l)) hh rfl
  intro e d
  refine Eq.trans (view_eq H (combine e d) (fun τ => seamPerm e (seamPerm d τ))
    (pairTurn S _) _ (pinTwo x y k) ?_ (twice_seam e d)) ?_
  · intro i u
    obtain ⟨⟨a,b⟩,rfl⟩ := (bundle S (finSumFinEquiv (m:=k+1) (n:=k+1))).surjective i
    rw [twice_bundle,pin_at]
    simp [atSites,atSite]
  dsimp only [H]
  rw [hybrid_mesh,inspect_smul,inspect_block (micro_preserves K B h _)
    (hybrid_symmetric _ _ _ _ _) (project_hybrid hp _ _ _ _)]
  rfl

end Mott.Tags
