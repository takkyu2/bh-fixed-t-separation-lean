module

public import Sweep.ProbeLimit
public import Mott.Moderate

/-! # Growth of the spatial scale on the full sequence of integer tori -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Scale
set_option synthInstance.maxSize 512


open Atlas Atlas.Stack Mott.Patch Wind.Resolvent Sweep.Chain
open Schedule (Moderate)
variable {e z u g H L m N M κ : ℕ} {ℓ : Layout H}
set_option exponentiation.threshold 4096

theorem raise_z {P : ℕ → Prop} (hp : ∀ᶠ z : ℕ in atTop, P z) :
    ∀ᶠ L : ℕ in atTop, ∀ z : ℕ, L^12 ≤ 2^(z^210) → P z := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_gt_atTop (2^(n^210):ℕ)] with L hL
  intro z hz
  refine hn _ (le_of_not_gt fun h => ?_)
  have hh := (Nat.le_self_pow (by decide : 12 ≠ 0) L).trans hz
  exact hL.not_ge (hh.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h.le _)))

theorem mild_nat {f : ℕ → ℕ} (h : Moderate (fun z => (f z:ℝ))) :
    ∀ᶠ z : ℕ in atTop, f z ≤ 2^z := by
  filter_upwards [h.eventual] with z hz using by exact_mod_cast hz

theorem base_small (hc : Climb ℓ g u z L) : 2^z ≤ L :=
  (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 208 ≠ 0) z)).trans hc.low

theorem base_log (hc : Climb ℓ g u z L) : z ≤ Nat.log 2 L :=
  Nat.le_log_of_pow_le (by decide) (base_small hc)

def depth (z : ℕ) := z^210
def threshold (z : ℕ) := 2000 * depth z

structure Parameters where
  H : ℕ
  b : ℕ
  g : ℕ
  m : ℕ
  κ : ℕ
  N : ℕ
  M : ℕ

namespace Parameters
variable (p : Parameters)

def core (z : ℕ) := z^(210*p.g)
def density (z : ℕ) := Book.siteFactor p.m * threshold z
def radius (z : ℕ) := 3*((31*p.core z+1)*p.H)
def stepRange (z : ℕ) := Book.travelBound p.κ p.N p.M (p.radius z)
def reach (z : ℕ) := p.radius z + p.stepRange z
def sizeCut (z : ℕ) := width (p.reach z)^3 * p.density z
def room (z : ℕ) := 2*(scope (p.sizeCut z) (p.reach z) + 40*p.core z) + 1
def radiusAt (e z : ℕ) := 3*((z^e+1)*p.H) + 4*p.stepRange z + 2
def comparison (e z : ℕ) := 2*(routeCost (p.density z) (p.radiusAt e z))^3

def blockCost (z : ℕ) := (p.κ+1)*((p.M+1)*p.H^3*(p.core z)^3)
def cover (z : ℕ) := 6*p.b*p.H*p.core z
def divisor (z : ℕ) :=
  2*p.blockCost z * week (p.κ+1) p.N p.M * (p.cover z)^3 + 1
def short (z L : ℕ) := L^3 / p.divisor z
def probes (z : ℕ) := width (p.reach z)^3 + 2*p.divisor z * threshold z + 1
def densityRate (z L : ℕ) := (p.probes z:ℝ) / (L:ℝ)^3

end Parameters

end Mott.Wind.Scale
