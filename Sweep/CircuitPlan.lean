module

public import Sweep.DoubleFit

/-! # Resources for two rows at each step -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

open Filter Schedule
set_option exponentiation.threshold 200000

structure CircuitPlan {H : ℕ} (ℓ : Layout H) (M C S t₀ m₀ u₀ : ℕ) (ε ζ : ℝ)
    (rates loss : ℕ → ℝ) (copies : ℕ → ℕ) : Prop where
  start : Costs ℓ M C S ε
  fine : FineRate ℓ.b ε
  amount : 4*m₀ ≤ 2^(8*u₀)
  order : ∀ a ≤ chartCount ℓ.b, ε ≤ rates a
  costs : ∀ a ≤ chartCount ℓ.b, Costs ℓ M C S (rates a)
  rates_ok : ∀ a ≤ chartCount ℓ.b, FineRate ℓ.b (rates a)
  quotas : ∀ a ≤ chartCount ℓ.b, Quota ℓ M t₀ (copies a) m₀ (rates a) ζ (loss a)
  room : ∀ a ≤ chartCount ℓ.b, 1 ≤ (m₀:ℝ)*loss a
  pay : ∀ a < chartCount ℓ.b, Transfer ℓ.B (rates a) (loss (a+1))
  thin : ∀ a ≤ chartCount ℓ.b, (options M H ℓ.B ℓ.K:ℝ)*(rates a)^(ℓ.K/2) ≤ (rates a)^32768
  length : 2*(C+S) ≤ M
  edge : DeepTile M ℓ t₀

namespace ScaleChoice
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}

variable {Y Z m : ℕ}

namespace Fit
variable (h : Fit b g K t v z H R B y σ)
include h

theorem circuit (hk : 2*(factor b*(100003+3*v)+32768) ≤ K) (hr : Rows z M) (he : n ≤ d)
    (hc : Climb (h.size.layout.resize he) g u Z L)
    (hx : ClimbExtra h.size.layout N M Z D (precision z) r)
    (hw : (↑(b^(4*m):ℕ):ℝ) ≤ Z)
    (hm : ∀ j ≤ 2*chartCount b, enoughFor h.size.layout z M (unitAt b y j) m) :
    CircuitPlan (h.size.layout.resize he) M (z^66000) (z^16) (H/2) m u (precision z) (target z)
      (fun j => precision (unitAt b y (2*j))) (fun j => allowance (unitAt b y (2*j)))
      (fun j => attempts (unitAt b y (2*j))) := by
  refine ⟨(h.size.base hr).costs he hc hx,h.fine h.lower,enough_depth hc hw,?_,?_,?_,?_,?_,?_,?_,h.size.double_rows hr,h.depth hr he⟩
  · exact fun j _ => h.precision_ge (lower_unit _ _ _) (h.below (2*j))
  · exact fun j _ => (h.enlarged hr (lower_unit _ _ _) (h.below (2*j))).costs he hc
      (h.enlarge_extra hx (lower_unit _ _ _) (h.below (2*j)))
  · exact fun j _ => h.fine (lower_unit _ _ _)
  · exact fun j hj => quotas_resize he (hm (2*j) (Nat.mul_le_mul_left 2 hj)).1
  · exact fun j hj => (hm (2*j) (Nat.mul_le_mul_left 2 hj)).2
  · exact fun j hj => h.payment hj
  exact fun j _ => h.half_counts hk hr (lower_unit _ _ _)

end Fit
end ScaleChoice
end Mott.Wind

