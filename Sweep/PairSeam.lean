module

public import Sweep.PairCount

/-! # Regrouping the two marked labels before taking the thermal trace -/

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

def combine (e : Index k q ≃ Fin N) (d : Index k p ≃ Fin q) : Index (k+k) p ≃ Fin N :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin p))).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl (Fin k)) d).trans e))

def pairTurn (S : Type) (k : ℕ) : Equiv.Perm (Config S (k+k)) :=
  (bundle S finSumFinEquiv).permCongr ((turn S k).prodCongr (turn S k))

omit [Fintype S] [DecidableEq S] in
theorem pair_turn (a b : Config S k) :
    pairTurn S k (bundle S finSumFinEquiv (a,b)) =
    bundle S finSumFinEquiv (turn S k a,turn S k b) := by simp [pairTurn]

omit [Fintype S] [DecidableEq S] in
theorem twice_bundle (e : Index k q ≃ Fin N) (d : Index k p ≃ Fin q)
    (a b : Config S k) (x : Config S p) :
    bundle S (combine e d) (bundle S finSumFinEquiv (a,b),x) =
      bundle S e (a,bundle S d (b,x)) := by
  have eq (s : Index k k) : (combine e d) (.inl (finSumFinEquiv s)) =
      e ((Equiv.sumCongr (Equiv.refl (Fin k)) d) (Equiv.sumAssoc _ _ _ (.inl s))) := by
    change e ((Equiv.sumCongr (Equiv.refl (Fin k)) d)
      (Equiv.sumAssoc _ _ _ (.inl (finSumFinEquiv.symm (finSumFinEquiv s))))) = _
    rw [Equiv.symm_apply_apply]
  funext l
  obtain ⟨i|j,rfl⟩ := e.surjective l
  · rw [bundle_at]
    rw [show e (.inl i) = _ from (eq (.inl i)).symm]
    rw [bundle_at,Sum.elim_inl,bundle_at]; rfl
  rw [bundle_at,Sum.elim_inr]
  obtain ⟨j|z,rfl⟩ := d.surjective j
  · rw [bundle_at]
    rw [show e (.inr (d (.inl j))) = _ from (eq (.inr j)).symm]
    rw [bundle_at,Sum.elim_inl,bundle_at]; rfl
  change bundle S (combine e d) _ ((combine e d) (.inr z)) = _
  rw [bundle_at,bundle_at]; rfl

omit [Fintype S] [DecidableEq S] in
theorem twice_seam (e : Index k q ≃ Fin N) (d : Index k p ≃ Fin q)
    (a : Config S (k+k)) (x : Config S p) (τ : Wiring p) :
    bundle S (combine e d) (a,x) ∘ seamPerm e (seamPerm d τ) =
      bundle S (combine e d) (pairTurn S k a,x ∘ τ) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (bundle S (finSumFinEquiv (m:=k) (n:=k))).surjective a
  rw [pair_turn,twice_bundle,twice_bundle,bundle_seam,bundle_seam]

omit [DecidableEq S] in
theorem twice_trace (e : Index k q ≃ Fin N) (d : Index k p ≃ Fin q) (H : LabelKernel S N) :
    (∑ τ : Wiring p, insertedTrace H (seamPerm e (seamPerm d τ))) / p.factorial =
      joined (H.submatrix (bundle S (combine e d)) (bundle S (combine e d))) (pairTurn S k) := by
  unfold joined symTrace insertedTrace
  rw [← sum_div,sum_comm (s := (univ : Finset (Config S (k+k))))]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  rw [← Equiv.sum_comp (bundle S (combine e d)),Fintype.sum_prod_type]
  simp only [twice_seam,entry,of_apply,submatrix_apply]

end Mott.Tags

