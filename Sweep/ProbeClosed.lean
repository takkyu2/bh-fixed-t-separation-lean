module

public import Sweep.ProbeMesh
public import Sweep.StackGain

/-! # Removing the canonical projection and charge-sector parameters -/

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


variable {l₀ l J F m₀ : ℕ} {η D₀ : ℝ}


variable {κ : ℕ}
open Cylinder
open scoped Fin.NatCast


open Wind.Resolvent Stack Short
namespace MeshLaw

open Catalogue

def fullFee (ℓ : Layout H) (ε η : ℝ) (L m J F a : ℕ) :=
  projectedFee ℓ ε η L m J F a (Wind.price L) comparison

set_option maxHeartbeats 750000 in
theorem mesh_closed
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
    (hsz : Book.RouteSizes ℓ κ N M l J m₀ L η) (he₀ : 0 < η) (hu₀ : η ≤ 1/2)
    (ha : 1 ≤ a) (hj : Book.siteFactor m * a ≤ J)
    (hk : 2 ≤ L^3) (hn : 2048 ≤ n+1) (hm : m ≤ n)
    (hr : 0 ≤ r) (hw : 0 ≤ w) :
    meshLoss (E.book T.blocks.calendar) hL hk le_rfl n hr hw he₀ hu₀
      (Book.comparisonCost ℓ κ N M l J) m₀ ≤ fullFee ℓ ε η L m J F a := by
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
  exact P.mesh_loss le_rfl hP hp T E (Marked.timing_size T hu) ht hk hL hn hm garden hz hu hext
    hb hh he hs hc hr hw hf hsz he₀ hu₀ ha hj (hw'.thin hL P.offset) hr' hh' comparison_pos.le hq

end MeshLaw
end Mott
