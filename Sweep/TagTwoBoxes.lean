module

public import Sweep.TagMean
public import Sweep.Explicit

/-! # Comparison on two arbitrary tori with a common cap and common time mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch
variable {R L k n m d K : ℕ} [NeZero L] {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site (width R)) k}

open Catalogue
variable {h' ε : ℝ}

variable {P : ℕ}

def tiltFactor (m : ℕ) (β : ℝ) := β * (2 * ((m+1:ℕ):ℝ) / compression m β)

theorem mesh_gap [NeZero P] [NeZero K]
    (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (H' : Dilute (cubicGraph P) K n m (cubicRates P r) t)
    (hr : 0 ≤ r) (hl : width R ≤ L) (hp : width R ≤ P) (hd : d ≤ R)
    (hlk : k+1 ≤ L^3) (hpk : k+1 ≤ P^3) (hK : 2 ≤ K) (hlK : L^3 ≤ K) (hpK : P^3 ≤ K)
    (hs : sized L m (elapsed n m t) ε) (hs' : sized P m (elapsed n m t) ε)
    (he : Real.exp (-(R:ℝ)) ≤ ε) (hc : tiltFactor m (elapsed n m t) * Real.exp (-(R:ℝ)) ≤ ε)
    (ht : t = w / (n+1:ℕ)) :
    |share (cubicMesh L (m+1) (n+1) r 0 w) (k+1) -
      share (cubicMesh P (m+1) (n+1) r 0 w) (k+1)| ≤
      2 * budget (k+1) m d r (elapsed n m t) ε := by
  obtain ⟨h,hh,hz⟩ := H.center hK
  obtain ⟨h',hh',hz'⟩ := H'.center hK
  have ha := potential_gap H H' hl hp hh hh' hz hz'
  have hδ : elapsed n m t * |h-h'| ≤ ε := by
    rw [tiltFactor,mul_assoc] at hc
    exact (mul_le_mul_of_nonneg_left ha (by linarith [H.beta])).trans hc
  have hδ' : elapsed n m t * |h'-h'| ≤ ε := by
    rw [sub_self,abs_zero,mul_zero]
    exact (Real.exp_pos _).le.trans he
  have hu := mesh_bound H hr hl hd hh hh' hz hδ he hs hlk hlK ht
  have hv := mesh_bound H' hr hp hd hh' hh' hz' hδ' he hs' hpk hpK ht
  rw [abs_sub_comm] at hv
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hu hv)

end Mott.Tags

