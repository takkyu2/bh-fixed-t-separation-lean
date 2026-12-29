module

public import Sweep.ParcelLocal

/-! # Finite mesh lower bound on the probability that two tags share a cycle -/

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

def totalFee (b C : ℕ) (y δ z w : ℝ) :=
  2 * (7*δ + travelCost b * (δ + 4 * invoice C z w)) +
    outlay C δ 1 δ w + 2*y*(1/C)*33

structure Affordable (G : Route ℓ h (κ+1) M C k ε) (a : ℕ) (D δ z : ℝ) : Prop where
  penalty : G.penalty a D ≤ δ
  small : ℓ.bulk G.small.j G.small.n / k ≤ z
  large : ℓ.bulk G.large.j G.large.n / k ≤ z

set_option maxHeartbeats 800000 in
theorem mesh_lower (G : Route ℓ h (κ+1) M C k ε) (B : StackPanel ℓ κ N M C₀ S ε D P.law)
    (hf : Affordable G a D δ z) {v : ℕ} (hv : 0 < v) (hs : ℓ.sideAt h*v ≤ L)
    (hδ : 1/(v:ℝ) ≤ δ)
    (hh : h < ℓ.d) (hw : L ≤ 6*ℓ.b * ℓ.sideAt ℓ.d) (hL : 3 ≤ L)
    (ht : Room (Fintype.card (ℓ.Index h)) (L^3) J (6*ℓ.sideAt h) (ℓ.sideAt h ^ 3)
      k (2*a) t r 1 δ) (hm : 2*a ≤ k) (hu : rapid P ℓ h k δ)
    (hc : 0 < C) (hy : 0 ≤ y) (hr : regular P.law ℓ h a θ z) :
    2*y*P.law.eval (fun q => Marked.mass k q.2) - y^2 ≤
      2*P.law.eval (fun q => gramMass q.2) + totalFee ℓ.b C y δ z
        (P.law.eval (fun q => Marked.mass a q.2) - P.law.eval (fun q => Marked.mass k q.2)) := by
  let v₀ := P.law.eval (fun q => Marked.mass a q.2) - P.law.eval (fun q => Marked.mass k q.2)
  have ht₁ := calm P C (R := G.small.rad ℓ) hf.small hr (le_refl v₀)
  have ht₂ := calm P C (R := G.large.rad ℓ) hf.large hr (le_refl v₀)
  have hd := (G.bound B hc (by omega) ht₁ ht₂).trans (mul_le_mul_of_nonneg_left
    (add_le_add hf.penalty le_rfl) zero_le_two)
  have hq := to_world P hv hs hh hw
  have hn : 0 ≤ travelCost ℓ.b := by unfold travelCost; positivity
  have he : 7/(v:ℝ) ≤ 7*δ := (by rw [show 7/(v:ℝ) = 7*(1/(v:ℝ)) by ring]; gcongr)
  have hl := local_drift P hh.le B.zone hL ht hm hu hc hy
  unfold totalFee
  unfold v₀ at hd
  linarith only [he,hl,hq,mul_le_mul_of_nonneg_left hd hn]

end Mott.Profile
