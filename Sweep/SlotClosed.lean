module

public import Sweep.SlotMesh
public import Sweep.MomentClosed

/-! # Short-cycle estimate on the exact unit-filling sector -/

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

open Catalogue

variable {H₁ : ℕ} {r₀ ρ : ℝ}
open Wind Wind.Recorder

set_option maxHeartbeats 1200000 in
theorem below_closed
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
    (hsz : Book.GateSizes ℓ κ N M l J m₀ m₁ L η)
    (hrare : Book.RareGates ℓ ε η L F) (had : Adequate u L (Book.gateCost ℓ κ N M l J) m₁ F η)
    (hgap : GapSize u L m₁ F H₁ η r₀) (hcut : ρ*(L:ℝ)^3*m₁*r₀ ≤ 1/2)
    (ha : 1 ≤ a) (hj : Book.siteFactor m * a ≤ J)
    (hk : 2 ≤ L^3) (hn : 2048 ≤ n+1) (hm : m ≤ n)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :
    (L:ℝ)^2 * (meshI L (L^3) (le_refl (L^3)) n m 0 hr hw i -
      meshMean Recorder.squares (sizeCut (L^3) ρ) L (L^3) (le_refl (L^3)) n m 0 hr hw i) ≤
      2 * lowCost L H₁ u.W (meshSignal (le_refl (L^3)) n m hr hw i (fun _ => 1))
        ((bondLaw L (L^3) n m hr hw).eval (bondMass (le_refl (L^3)))) +
      defect ℓ ε L m J a := by
  obtain ⟨h,hh',hq,hc'⟩ := Wind.cubic_uniform hw' hL hk n
  let P := hw'.law hL (hh'.trans (by norm_num)) n
  have hP : P.Projected (L^3) (Wind.price L) := by
    rw [MeshLaw.Projected,Wind.price]
    have hx := P.histories_pos (le_refl (L^3))
    have hd := comparison_pos
    refine le_trans (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← P.histories_sector,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rootVol_upper (by omega)) (by positivity)) hx.le
  have hp : 0 ≤ Wind.price L := mul_nonneg (mul_pos zero_lt_two comparison_pos).le (sq_nonneg _)
  exact P.mesh_below le_rfl hP hp T E (Marked.timing_size T hu) ht hk hL hn hm garden hz hu hext
    hb hh he hs hc hr hw hf hsz hrare had hgap hcut ha hj (hw'.thin hL P.offset) hr' hh' comparison_pos.le hq i

end MeshLaw
end Mott
