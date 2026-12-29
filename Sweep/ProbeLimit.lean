module

public import Sweep.ProbeClosed

/-! # A physical bound on the sum of individual winding squares, with no mesh remainder -/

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

set_option maxHeartbeats 800000 in
theorem probe_limit {v g : ℝ} {j₁ j₂ t : ℕ} {R₀ : ℝ}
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
    (hv : 0 < v) (hg : 0 < g) (hr : r = g⁻¹) (hy : beta s' r = v*g)
    (hs₀ : sizing L (Book.comparisonCost ℓ κ N M l J) j₁ j₂ m₀ t R₀)
    (i : Axis) :
    (L:ℝ)^2 * Sweep.I v g i L ≤
      budgetBill (Book.comparisonCost ℓ κ N M l J) j₁ j₂ m₀ t L R₀ η v
        (fullFee ℓ ε η L m J F a) := by
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have ht₀ : w = v*g/((m+1:ℕ):ℝ) := by
    rw [eq_div_iff (by positivity),mul_comm,← hw'.length,hy]
  subst w r
  by_contra! h
  have hbill := actual_bill_eventually (E.book T.blocks.calendar) hL hk le_rfl hv hg he₀ hu₀ hs₀ i _ h
  obtain ⟨n,hn,hm,h₁⟩ := ((eventually_ge_atTop (2048:ℕ)).and
    ((eventually_ge_atTop m).and hbill)).exists
  have hf' := mesh_closed T E hw' hr' hL ht garden hz hu hext hb hh he hs hc hf hsz he₀ hu₀ ha hj
    hk (by omega) hm (inv_nonneg.mpr hg.le) (Wind.Full.stepTime m hv hg)
  exact h₁.not_ge (invoice_mono _ _ _ _ _ _ _ he₀.le le_rfl le_rfl hf')

end MeshLaw
end Mott
