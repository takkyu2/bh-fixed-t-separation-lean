module

public import Sweep.PairLength

/-! # Two disjoint marked cycles with ordered roots -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Loops
set_option synthInstance.maxSize 512


variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p q k n : ℕ}


theorem twice_sum (f : Equiv.Perm X → ℝ) (hn : Fintype.card X = k+1+q)
    (hq : q = k+1+p) {v : ℝ}
    (hv : ∀ (e : Index (k+1) q ≃ X) (d : Index (k+1) p ≃ Fin q),
      (∑ τ, f (seamPerm e (seamPerm d τ))) / p.factorial = v) :
    (∑ σ, f σ * (countLength σ (k+1) * (countLength σ (k+1) - (k+1:ℕ)))) /
      (Fintype.card X).factorial = v := by
  let g := fun σ => f σ * (countLength σ (k+1) - (k+1:ℕ))
  have hh (e : Index (k+1) q ≃ X) : (∑ τ, g (seamPerm e τ)) / q.factorial = v := by
    have he := cycle_sum (fun τ => f (seamPerm e τ)) ((Fintype.card_fin q).trans hq) (hv e)
    simpa only [g,remove_length,add_sub_cancel_left,Fintype.card_fin] using he
  refine Eq.trans ?_ (cycle_sum g hn hh)
  exact congrArg (· / ((Fintype.card X).factorial:ℝ))
    (sum_congr rfl fun σ _ => by unfold g; ring)

end Sweep.Loops

