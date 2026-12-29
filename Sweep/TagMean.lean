module

public import Sweep.TagComparison

/-! # A bound for the complete canonical cycle fraction by a common box value -/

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

theorem near_average {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {X C : ℝ}
    (ha : ∀ i, |f i - X| ≤ C) : |(∑ i, f i) / Fintype.card I - X| ≤ C := by
  have hp : 0 < (Fintype.card I : ℝ) := by positivity
  have h := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => ha i)
  rw [sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at h
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm C]
  exact h

theorem mesh_same (L m n : ℕ) (r h w : ℝ) :
    cubicMesh L m n r 0 w = cubicMesh L m n r h w := by
  have he : slice (L^3) 0 (cubicRates L r) (w/n) = slice (L^3) h (cubicRates L r) (w/n) := by
    ext a b
    rw [slice_apply,slice_apply,diagonalEnergy_unit_filling,diagonalEnergy_unit_filling]
  rw [cubicMesh,cubicMesh,mesh,mesh,he]

variable [NeZero K] (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hr : 0 ≤ r) (hl : width R ≤ L) (hd : d ≤ R)
    (hh : |h| ≤ 1/8) (hh' : |h'| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (hc : elapsed n m t * |h-h'| ≤ ε) (he : Real.exp (-(R:ℝ)) ≤ ε)
    (hs : sized L m (elapsed n m t) ε)
include H hr hl hd hh hh' hz hc he hs

theorem mesh_bound (hk : k+1 ≤ L^3) (hk' : L^3 ≤ K)
    (hw : t = w / (n+1:ℕ)) :
    |share (cubicMesh L (m+1) (n+1) r 0 w) (k+1) -
      field (k+1) (elapsed n m t) h' * allowance (k+1) r (elapsed n m t) *
        cubeMean K n m R d k r t h'| ≤ budget (k+1) m d r (elapsed n m t) ε := by
  have ht : ((m+1:ℕ):ℝ) * w = elapsed n m t := by rw [hw,elapsed_eq]
  rw [mesh_same L _ _ _ h,cubicMesh,share_marked (B := cubicRates L r) (site_card L).symm hk hk'
    (supported_traffic (fun _ => r)) H.diag,ht,← hw]
  have htag : tagged (K := K) (n := n) (m := m) (k+1) (cubicRates L r) t =
      fun A => ∑ x, rootedWeight x k r t A := by
    funext A
    exact cut_split _
  rw [htag,marked_sum,mul_sum,← site_card L]
  exact near_average (root_bound H hr hl hd hh hh' hz hc he hs k)

end Mott.Tags

