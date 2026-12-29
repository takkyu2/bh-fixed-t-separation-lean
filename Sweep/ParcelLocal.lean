module

public import Sweep.ParcelTest
public import Sweep.ParcelDrift
public import Sweep.TicketAverage

/-! # Local profile strength from the split and merge identity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)
variable {H l d : ℕ} {ℓ : Layout H} {z w : ℝ}
open Tip
variable {κ h M N C₀ S : ℕ} {ε δ ξ D y : ℝ}

theorem grid_power (ℓ : Layout H) (l : ℕ) :
    (P.draw (ℓ.Index l)).eval (fun z => power z.1 (ℓ.area L l z.2)) =
      strength P (ℓ.sideAt l) 0 := by
  rw [MeshLaw.draw,Weighted.paired_eval,Weighted.eval_swap]
  simp_rw [show ∀ i, P.law.eval (fun q => power q (ℓ.area L l i)) = strength P (ℓ.sideAt l) 0
    from fun i => strength_const P _ (ℓ.root l i)]
  exact Weighted.const_eval _ (unif_total _) _

theorem grid_energy (ℓ : Layout H) (l : ℕ) :
    (P.draw (ℓ.Index l)).eval (fun z => energy z.1.1 (ℓ.area L l z.2)) ≤ 33 := by
  rw [MeshLaw.draw,Weighted.paired_eval,Weighted.eval_swap]
  refine (unif (ℓ.Index l)).eval_upper (unif_total _) fun i _ => ?_
  exact energy_mean P (A := ℓ.area L l i) (boxLaw_total L (ℓ.sideAt l) (ℓ.root l i))

theorem local_drift (hl : h ≤ ℓ.d) (hz : ℓ.zoned L) (hL : 3 ≤ L)
    (ht : Room (Fintype.card (ℓ.Index h)) (L^3) J (6*ℓ.sideAt h) (ℓ.sideAt h ^ 3)
      k (2*a) t r 1 δ) (hm : 2*a ≤ k) (hu : rapid P ℓ h k ξ)
    (hc : 0 < C) (hy : 0 ≤ y) :
    2*y*P.law.eval (fun q => Marked.mass k q.2) - y^2 ≤
      2*strength P (ℓ.sideAt h) 0 + outlay C δ 1 ξ
        (P.law.eval (fun q => Marked.mass a q.2) - P.law.eval (fun q => Marked.mass k q.2)) +
      2*y*(1/C)*33 := by
  have hh := (P.draw (ℓ.Index h)).eval_mono fun z _ => local_lower z.1 (ℓ.area L h z.2) hc k hy
  rw [Weighted.eval_sub,Weighted.eval_mul,Weighted.const_eval _ (P.draw_total _),
    Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul _ (2*y*(1/C)),
    mean_mass P,grid_power P] at hh
  exact hh.trans (add_le_add (add_le_add le_rfl (negative_drift P hl hz hL ht hm hu C))
    (mul_le_mul_of_nonneg_left (grid_energy P _ _) (by positivity)))

end Mott.Profile
