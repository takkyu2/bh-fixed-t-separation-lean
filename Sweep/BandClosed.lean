module

public import Sweep.BandCentered

/-! # A finite bound after eliminating all configuration-dependent costs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
open Calendar
variable {Q V : ℕ} {s q D : ℝ}
  {T : Timing s r q V Q b d m w}


variable {u : Wind.Resolvent.Cutoffs} {l₀ l J F m₀ m₁ : ℕ} {η D₀ : ℝ}


variable {κ : ℕ}
open Cylinder
open scoped Fin.NatCast


open Wind.Resolvent Stack Short
namespace MeshLaw
open Wind.Twin Wind.Full

variable {H₁ : ℕ} {r₀ ρ : ℝ}
open Wind Wind.Recorder

open Spatial Catalogue
variable {A : Bands}

set_option maxHeartbeats 1200000 in
theorem band_closed
    {s' : ℝ} (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
    (hw' : MeshSize s' r w m) (hr' : boosted r ≤ strength) (hL : 3 ≤ L)
    (ht : κ+1 ≤ ℓ.b^ℓ.n)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Costs ℓ M C S ε)
    (hf : Stack.roomy ℓ (κ+1) M (week (κ+1) N M * F))
    (hsz : Book.GateSizes ℓ κ N M l J m₀ A.m L η)
    (hrare : Book.RareGates ℓ ε η L F) (had : Adequate u L A.Q A.m F η)
    (hA : A.Fits L) (hQ : A.Q = Book.gateCost ℓ κ N M l J) (hr₁ : η ≤ A.r)
    {I c : ℕ} (hi : A.radius ≤ I)
    (hl : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol L))
    (ha' : 0 < c) (hz' : Patch.width (2*I+1) ≤ L) (hb' : 2 * Patch.width (3*c+A.radius) ≤ L)
    (hs' : 6 * (c:ℝ) ≤ A.R)
    (ha : 1 ≤ a) (hj : Book.siteFactor m * a ≤ J)
    (hp₀ : L^3 ≤ K) (hk : 2 ≤ K) (hn : 2048 ≤ n+1) (hm : m ≤ n)
    (hr : 0 ≤ r) (hw : 0 ≤ w) :
    bandMesh T E hp₀ hk hL n hr hw hA ≤
      A.fixedCost u L ((bondLaw L K n m hr hw).eval (Bands.bondLow hp₀ A.R))
        ((bondLaw L K n m hr hw).eval (bondMass hp₀)) +
      26 * A.unitBill L m I c (((m+1:ℕ):ℝ) * w) + 48018 * defect ℓ ε L m J a := by
  obtain ⟨h,hh',hq,hc'⟩ := Wind.cubic_uniform hw' hL hk n
  let P := hw'.law hL (hh'.trans (by norm_num)) n
  have hP : P.Projected K (Wind.price L) := by
    rw [MeshLaw.Projected,Wind.price]
    have hx := P.histories_pos hp₀
    have hd := comparison_pos
    refine le_trans (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← P.histories_sector,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rootVol_upper (by omega)) (by positivity)) hx.le
  have hp : 0 ≤ Wind.price L := mul_nonneg (mul_pos zero_lt_two comparison_pos).le (sq_nonneg _)
  refine (P.mesh_bands hp₀ hP hp T E (Marked.timing_size T hu) ht hk hL hn hm garden hz hu hext
    hb hh he hs hc hr hw hf hsz hrare had hA hQ hr₁ ha hj (hw'.thin hL P.offset) hr' hh' comparison_pos.le hq).trans ?_
  exact add_le_add (add_le_add le_rfl
    (subtotal_filled hw' hL hk hr hw hA hi hl ha' hz' hb' hs' _ n)) le_rfl

end MeshLaw

end Mott
