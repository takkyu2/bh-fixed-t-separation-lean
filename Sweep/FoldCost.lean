module

public import Sweep.WindowFactor
public import Sweep.MomentBoard

/-! # A simultaneous affine bound for marked arcs and the energy of the averaged walk -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


namespace Window

variable {h V X x y : ℝ} {i j k a b c : ℤ}

variable {H L Q m F d : ℕ} {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ} {η Φ Y : ℝ}

open Sweep.Chain TestSet Spray Mott.Wind.Scale


variable {T G Z a₀ b₀ c₀ d₀ : ℝ}

theorem remainder_pos (L Q m H : ℕ) (u : Cutoffs) (ht : 0 ≤ T) (hg : 0 ≤ G)
    (hz : 0 ≤ Z) (hy : 0 ≤ Y) : 0 ≤ remainder L Q m H u T G Z Y := by
  have h₁ := fourthCost_pos L u.W hg hy
  have h₂ := lowCost_pos L H u.W ht hz
  have h₃ := traceLoss_pos L Q u.J u.N m u.R h₁
  unfold remainder driftCost sharedCost
  positivity

theorem remainder_mono (L Q m H : ℕ) (u : Cutoffs) (ht : a₀ ≤ T) (hg : b₀ ≤ G)
    (hz : c₀ ≤ Z) (hy : d₀ ≤ Y) :
    remainder L Q m H u a₀ b₀ c₀ d₀ ≤ remainder L Q m H u T G Z Y := by
  have h₁ := fourthCost_mono L u.W hg hy
  have h₂ := lowCost_mono L H u.W ht hz
  have h₃ := traceLoss_mono L Q u.J u.N m u.R h₁
  unfold remainder driftCost sharedCost
  gcongr

theorem remainder_eval {Ω : Type} (P : Weighted Ω) (hp : P.total = 1)
    (L Q m H : ℕ) (u : Cutoffs) (T G Z Y : Ω → ℝ) :
    P.eval (fun z => remainder L Q m H u (T z) (G z) (Z z) (Y z)) =
      remainder L Q m H u (P.eval T) (P.eval G) (P.eval Z) (P.eval Y) := by
  simp only [remainder,driftCost,sharedCost,traceLoss,lowCost,fourthCost,div_eq_mul_inv,
    Weighted.eval_right,Weighted.eval_mul,Weighted.eval_add,P.const_eval hp]

/-- With no probe selection we estimate the square of the total retained current. -/
def multiplier : Option Bool → ℝ
  | none => 0
  | some _ => 2

def marked (D : Switches ι α) (S : Spray α) (q : α → ℝ) (b : Option Bool) :=
  match b with
  | none => currentSquare D S q
  | some true => renewal D S q
  | some false => probesMean D S q

theorem Range.both [NeZero L] (g : Range L H Q m) (D : Switches ι α)
    (hb : D.Built) (hf : Embedded D s q₃) (hq : Crowded s Q)
    (ha : Adequate u L Q m F η) (ht : u.N ≤ u.n) (hp : F ≤ L^3) (hr : η ≤ coarse L H)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0)
    (j : Axis) (c : Toss ι) (b : Option Bool) :
    let T := flow (q₃ j) univ ^ 2
    let Z := baseMass s q₃ (D.run c)
    let I := (fair ι).law.eval fun d => self (q₃ j) (D.run d)
    |multiplier b*I - marked D (g.sample α) (q₃ j) b| ≤ remainder L Q m H u T (T^2) Z (Z^2) := by
  have hh := g.factor D hb hf hq ha ht hp hr ho j c
  rcases b with _ | ⟨_|_⟩
  · intro T Z I
    have hc : 0 ≤ currentSquare D (g.sample α) (q₃ j) :=
      Weighted.eval_nonneg _ fun _ _ => sq_nonneg _
    simp only [multiplier,zero_mul,marked,zero_sub,abs_neg,abs_of_nonneg hc]
    refine (drift_plan D hb hf hq ha (g.gap ht hp hr) (compared_opening D ho) j c).trans ?_
    have hz : 0 ≤ Z := base_pos _ _ _
    have ht₀ : 0 ≤ T := sq_nonneg _
    have h₁ := fourthCost_pos L u.W (sq_nonneg T) (sq_nonneg Z)
    have h₂ := lowCost_pos L H u.W ht₀ hz
    unfold remainder sharedCost
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) h₂)) (by positivity)
  · exact hh.1
  exact hh.2


end Window

end Mott.Wind.Resolvent
