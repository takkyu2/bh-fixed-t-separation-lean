module

public import Sweep.CancelBlend

/-! # Reduction of the off-diagonal covariance to unweighted arc estimates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}

variable {γ E : ℝ}

variable {p : PairSettings} (H T₀ : Spray α)


def probesSquare (q : α → ℝ) :=
  (blend ι S).eval fun a => arcPower (D.run a.1) (marks a.2) q ^ 2

def earlyMean (n : ℕ) (q : α → ℝ) :=
  (blend ι S).eval fun a => earlyTotal (D.run a.1) (marks a.2) n q

def signalMean (n : ℕ) (q : α → ℝ) :=
  (blend ι S).eval fun a => signalTotal D (marks a.2) q n a.1

def covBudget (p : PairSettings) (N : ℕ) (E r X Y A B Φ : ℝ) :=
  4*p.b*(E+p.e)*X + 4*p.b*p.γ*Y +
  2*p.b*p.e⁻¹*A +
  6*p.e⁻¹*((N:ℝ)^2/((p.n:ℝ)^2*p.Λ))*B +
  (N:ℝ)^4 * Real.exp (2*r*N-p.b) +
  4*p.b*p.γ⁻¹*(1 + p.n*((N:ℝ)^2/((p.n:ℝ)^2*p.Λ)))^2 * Φ

theorem covariance_reduction (hb : D.Built) (hp : p.Fits L Q)
    (hr : ∀ x, S.p x = r) (hh : ∀ x, H.p x = κ) (ht : ∀ x, S.p x = H.p x * T₀.p x)
    (he : 0 < η) (hl : η ≤ κ) (hu : κ ≤ 1/2)
    (hq : ∀ x, |q x| ≤ 1) (s : α → Site L) (m F : ℕ) :
    |covariance D S q| ≤
      covBudget p (Fintype.card α) (p.error α m) r (probesMean D S q) (probesSquare D S q)
        (earlyMean D S p.n q) (signalMean D S p.n q) (roundRisk D η κ s Q m F p.k p.R p.δ) := by
  refine (cancel_blend D S H T₀ hb hp ht hq s m).trans ?_
  have h₁ := blended_many (ι := ι) S hr p.b
  have h₂ := round_rate D H hb hh he hl hu hp.noise p.δ s Q m F p.k
  rw [Weighted.event_flag] at h₁ h₂
  have hh₁ := hp.coarse
  have hh₂ := hp.loss
  simp only [coarseLoss,fineLoss,Weighted.eval_add,Weighted.eval_mul,covBudget,
    probesMean,probesSquare,signalMean,earlyMean,strengthCap,pairLoss]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

end Mott.Wind.Resolvent
