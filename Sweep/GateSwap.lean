module

public import Sweep.ReturnAgreement
public import Sweep.ShiftNormal

/-! # Transposition of the two return outlets at the last band of a cyclic clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512


open Wind.Resolvent
variable {ι τ : Type} {p k N M : ℕ}

namespace Lane

theorem fixed_swap {γ : Type} {a b x : γ} (ha : x ≠ a) (hb : x ≠ b) :
    swap a b x = x := swap_apply_of_ne_of_ne ha hb

theorem seam_exchange (ξ : Wiring p) (a b : Fin p) (z : Port ((k+1)*p) N M) :
    dial (seamOnly N M (next k (swap a b * ξ))) z =
      @swap (Port ((k+1)*p) N M) (fun i j => propDecidable (i = j))
        (initial k N M a) (initial k N M b) (dial (seamOnly N M (next k ξ)) z) := by
  obtain ⟨⟨i,l⟩,u⟩ := z
  rw [dial_apply,dial_apply,seamOnly,seamOnly]
  by_cases ht : (i,l) = terminal N M
  swap
  · rw [ite_eq_right ht,ite_eq_right ht]
    have hn (x : Fin p) : (tick N M (i,l),(1 : Wiring ((k+1)*p)) u) ≠ initial k N M x := by
      intro e
      apply ht
      apply (tick N M).injective
      exact (congrArg Prod.fst e).trans (by change (0,0) = _; simp [terminal])
    exact (fixed_swap (hn a) (hn b)).symm
  rw [ite_eq_left ht,ite_eq_left ht,ht,show tick N M (terminal N M) = (0,0) by simp [terminal]]
  obtain ⟨j,d,rfl⟩ : ∃ j d, join j d = u := ⟨_,_,join_view u⟩
  rw [next_apply,next_apply,move,move]
  by_cases hj : j = Fin.last k
  · rw [ite_eq_left hj,ite_eq_left hj,hj,finRotate_last,Perm.mul_apply]
    exact (swap_map (initial k N M) a b (ξ d)).symm
  rw [ite_eq_right hj,ite_eq_right hj]
  have hn (x : Fin p) :
      ((0,0),join (finRotate _ j) ((1 : Wiring p) d)) ≠ initial k N M x := by
    intro e
    have ha : finRotate _ j = 0 := (eq_join.mp (congrArg Prod.snd e)).1
    exact hj ((finRotate _).injective (ha.trans finRotate_last.symm))
  exact (fixed_swap (hn a) (hn b)).symm

theorem vehicle_exchange [DecidableEq ι] (D : Stage ι (Fin (k+1) × τ) p)
    (α : Stamp N M ≃ τ) (c : Toss ι) (ξ : Wiring p) (a b : Fin p) :
    vehicle D α c (swap a b * ξ) =
      @swap (Port ((k+1)*p) N M) (fun i j => propDecidable (i = j))
        (initial k N M a) (initial k N M b) * vehicle D α c ξ := by
  ext z : 1
  exact seam_exchange ξ a b ((level D α).flip c z)

end Lane
end Mott
