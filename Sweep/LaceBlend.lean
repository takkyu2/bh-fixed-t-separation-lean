module

public import Sweep.LaceSplit
public import Sweep.SharePair

/-! # Averaging the length sample comparison over two nested mark densities -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks

variable {q l : α → ℝ} {d n : ℕ} {δ e : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {c : Toss ι} {Λ : ℝ}
variable {u : Fin d → P} {F : Perm α → ℝ}

variable {p : PairSettings} {L Q m : ℕ}
open Sweep.Chain

open Spray
variable (S H T₀ : Spray α) {r η κ : ℝ}


def meanGap (l q : α → ℝ) (d : ℕ) :=
  (blend ι S).eval fun a =>
    packets (D.run a.1) (marks a.2) l q d - independent (D.run a.1) (marks a.2) l q d

theorem blend_step (hD : D.Built) (hp : p.Fits L Q)
    (ht : ∀ x, S.p x = H.p x * T₀.p x)
    (hc : p.b*(2*p.n*δ) ≤ 1) (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ δ)
    (hd : 0 ≤ δ) (hm : flow l univ ≤ 1) (hq : ∀ i, |q i| ≤ 1) (s : α → Site L)
    (m d : ℕ) :
    |meanGap D S l q d| ≤ factor d * (
      (blend ι S).eval (fun a => coarseCost D p m δ (marks a.2) q a.1) +
      (blend ι H).eval (fun a => fineCost D p s Q m (marks a.2) a.1)) := by
  unfold meanGap
  simp only [blend_reverse]
  have he := thin_expectation S H T₀ ht
    (fun P => (fair ι).law.eval fun c =>
      packets (D.run c) P l q d - independent (D.run c) P l q d)
    (fun P => factor d * (fair ι).law.eval (coarseCost D p m δ P q))
    (fun U => factor d * (fair ι).law.eval (fineCost D p s Q m U)) (fun P U h => by
      rw [← mul_add,← Weighted.eval_add]
      exact packet_step D hD hp h hc hl hl' hd hm hq s m d)
  rw [Weighted.eval_mul,Weighted.eval_mul,← mul_add] at he
  exact he

theorem collide_mean (hr : ∀ x, S.p x = r) (n : ℕ) :
    (blend ι S).eval (fun a => flag (collision (D.run a.1) (marks a.2) n)) ≤
      Fintype.card α * (n:ℝ) * r^2 := by
  rw [blend,Weighted.paired_eval]
  refine le_trans ?_ (Weighted.const_eval (fair ι).law (fair ι).total
    (Fintype.card α * (n:ℝ) * r^2)).le
  exact Weighted.eval_mono _ fun c _ => collision_law S hr (D.run c) n

def budget (p : PairSettings) (α : Type) [Fintype α] (m : ℕ) (δ r X Y A B Φ : ℝ) :=
  let N : ℝ := Fintype.card α
  6*p.b*(p.error α m + p.e + 4*p.b*p.n*δ)*X + 12*p.b*p.γ*Y +
    4*p.b*p.e⁻¹*A + 6*p.b^2*p.e⁻¹*strengthCap α p.n p.Λ*B +
    6*p.b*p.γ⁻¹*(N*p.n*r^2) + N^4 * Real.exp (2*r*N-p.b) +
    6*p.b*p.γ⁻¹*pairLoss α p.n p.Λ ^ 2 * Φ

variable [NeZero L]

theorem blend_bound (hD : D.Built) (hp : p.Fits L Q)
    (hr : ∀ x, S.p x = r) (hh : ∀ x, H.p x = κ) (ht : ∀ x, S.p x = H.p x * T₀.p x)
    (he : 0 < η) (hη : η ≤ κ) (hu : κ ≤ 1/2)
    (hc : p.b*(2*p.n*δ) ≤ 1) (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ δ)
    (hd : 0 ≤ δ) (hm : flow l univ ≤ 1) (hq : ∀ i, |q i| ≤ 1) (s : α → Site L)
    (m F d : ℕ) :
    |meanGap D S l q d| ≤ factor d * budget p α m δ r (probesMean D S q) (probesSquare D S q)
      (earlyMean D S p.n q) (signalMean D S p.n q) (roundRisk D η κ s Q m F p.k p.R p.δ) := by
  refine (blend_step D S H T₀ hD hp ht hc hl hl' hd hm hq s m d).trans
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (factor_ge d)))
  have h₁ := blended_many (ι := ι) S hr p.b
  have h₂ := round_rate D H hD hh he hη hu hp.noise p.δ s Q m F p.k
  rw [Weighted.event_flag] at h₁ h₂
  have h₃ := collide_mean D S hr p.n
  have hh₁ := hp.coarse
  have hh₂ := hp.loss
  simp only [coarseCost,fineCost,Weighted.eval_add,Weighted.eval_mul,budget,
    probesMean,probesSquare,signalMean,earlyMean]
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (by positivity)))
    (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

end Mott.Wind.Resolvent.Lace
