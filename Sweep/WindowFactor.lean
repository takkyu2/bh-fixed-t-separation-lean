module

public import Sweep.WindowSigned

/-! # The factor of two for actual arc powers and for the renewal energy -/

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


def remainder (L Q m H : ℕ) (u : Cutoffs) (T G Z Y : ℝ) :=
  2 * lowCost L H u.W T Z + driftCost L Q m H u T G Z Y + sharedCost L u.W G Y / H

theorem sharing (D : Switches ι α) (S : Spray α) (hs : Covers D S) (q : α → ℝ)
    {A B C : ℝ} (ha : missedPower D S q ≤ A) (hb : currentSquare D S q ≤ B)
    (hc : |covariance D S q| ≤ C) :
    let I := (fair ι).law.eval fun c => self q (D.run c)
    |2*I - probesMean D S q| ≤ 2*A+B+C ∧ |2*I - renewal D S q| ≤ 2*A+B+C := by
  intro I
  have hr : renewal D S q = probesMean D S q + 2 * missedPower D S q := by
    rw [renewal_eq D S hs q,Weighted.eval_add,Weighted.eval_mul]; rfl
  have h₁ : 0 ≤ missedPower D S q :=
    Weighted.eval_nonneg _ fun _ _ => sum_nonneg fun _ _ => cost_nonneg _ _
  have h₂ : 0 ≤ currentSquare D S q := Weighted.eval_nonneg _ fun _ _ => sq_nonneg _
  have hh : 2*I = renewal D S q + currentSquare D S q + covariance D S q :=
    exact_renewal D S hs q
  obtain ⟨h₃,h₄⟩ := abs_le.mp hc
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [hr,h₁,h₂,h₃,h₄,hh,ha,hb]

theorem Range.factor [NeZero L] (g : Range L H Q m) (D : Switches ι α)
    (hb : D.Built) (hf : Embedded D s q₃) (hq : Crowded s Q)
    (ha : Adequate u L Q m F η) (ht : u.N ≤ u.n) (hp : F ≤ L^3) (hr : η ≤ coarse L H)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0)
    (j : Axis) (c : Toss ι) :
    let T := flow (q₃ j) univ ^ 2
    let Z := baseMass s q₃ (D.run c)
    let I := (fair ι).law.eval fun d => self (q₃ j) (D.run d)
    let A := remainder L Q m H u T (T^2) Z (Z^2)
    |2*I - probesMean D (g.sample α) (q₃ j)| ≤ A ∧
    |2*I - renewal D (g.sample α) (q₃ j)| ≤ A := by
  have hh := g.gap ht hp hr
  have hu := compared_opening D ho
  exact sharing D (g.sample α) (covers_all D g.pins_pos g.pins_small) _
    (missed_plan D hb hf hq ha hh hu j c) (drift_plan D hb hf hq ha hh hu j c)
    (g.signed D hb hf hq ha ho hr j c)


end Window

end Mott.Wind.Resolvent
