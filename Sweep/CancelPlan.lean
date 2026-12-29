module

public import Sweep.CancelSplit

/-! # Arithmetic parameters for two nested iid sets of marks -/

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


structure PairSettings where
  n : ℕ
  k : ℕ
  Λ : ℝ
  R : ℝ
  ρ : ℝ
  δ : ℝ
  γ : ℝ
  e : ℝ
  b : ℝ

structure PairSettings.Fits (p : PairSettings) (L Q : ℕ) : Prop where
  side : 1 ≤ Q
  floor : 0 < p.Λ
  reach : 0 < p.n
  noise : 0 < p.R
  mean : 0 ≤ p.ρ
  coarse : 0 ≤ p.b
  ratio : 0 < p.e
  small : p.e ≤ 1
  loss : 0 < p.γ
  cap : 2*p.δ*Q ≤ (L:ℝ)^3
  many : 2*Q*p.Λ ≤ (L:ℝ)^3
  smallArc : (p.k:ℝ)*Q ≤ p.ρ*(L:ℝ)^3

def PairSettings.error (p : PairSettings) (α : Type) [Fintype α] (m : ℕ) :=
  intensityError α p.n p.k m p.Λ p.R p.ρ p.δ

variable {p : PairSettings}

omit [NeZero L] in
theorem PairSettings.Fits.error_nn (h : p.Fits L Q) (α : Type) [Fintype α] (m : ℕ) :
    0 ≤ p.error α m := by
  have h₁ := h.floor
  have h₂ := h.noise
  have h₃ := h.mean
  unfold PairSettings.error intensityError strengthCap
  positivity

omit [NeZero L] in
theorem cancel_point (hb : D.Built) (hp : p.Fits L Q)
    (h : P ⊆ U) (hP : (#P:ℝ) ≤ p.b) (q : α → ℝ) (s : α → Site L) (m : ℕ) (c : Toss ι) :
    |compensated D P U q p.n p.Λ c| ≤
      coarseLoss D P q p.n p.Λ (p.error α m) p.e p.γ p.b c +
      fineLoss D s Q m p.k p.n p.Λ p.R p.δ p.γ p.b U c := by
  let B := ¬roundSafe D s Q m p.k p.R p.δ c U
  have hw : 0 ≤ p.error α m + pairLoss α p.n p.Λ * flag B := by
    have hh := hp.floor
    exact add_nonneg (hp.error_nn α m)
      (mul_nonneg (by unfold pairLoss strengthCap; positivity) (flag_nonneg _))
  refine (compensated_bound D hb hp.floor hp.reach hp.ratio hp.small hP hw
    (fun _ hx _ hy hn => intensity_all D hb hp.side hp.floor hp.reach hp.noise.le hp.mean
      hp.cap hp.many hp.smallArc h hx hy hn c s m) q).trans ?_
  have he := indicator_young hp.loss B (arcPower (D.run c) P q) (pairLoss α p.n p.Λ)
  have hc := hp.coarse
  unfold coarseLoss fineLoss
  dsimp only
  rw [flag_zero (not_lt.mpr hP),mul_zero,add_zero]
  dsimp only [B] at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he hc]

end Mott.Wind.Resolvent
