module

public import Sweep.MomentCurrent

/-! # Scale conditions for the geometric comparison of quadratic readings -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


open Sweep.Chain TestSet Spray Mott.Wind.Scale
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
variable {L Q J m t n k F : ℕ} {η : ℝ}


structure Cutoffs where
  J : ℕ
  N : ℕ
  t : ℕ
  n : ℕ
  k : ℕ
  R : ℝ
  δ : ℝ
  ρ : ℝ
  κ : ℝ
  W : ℝ

structure Adequate (u : Cutoffs) (L Q m F : ℕ) (η : ℝ) : Prop where
  usual : QuartSize L Q u.J u.N m u.t u.R u.δ
  allowed : Allowance u.W Q u.J m u.t u.n u.k u.R u.δ η u.κ L
  positive : 0 < u.δ
  density : 0 < η
  top : 16*η ≤ 1/2
  levels : 1 ≤ u.n
  dyadic : 1 ≤ (2:ℝ)^u.n*η
  small : (F:ℝ)*Q ≤ u.ρ*(L:ℝ)^3
  lower : 0 ≤ u.ρ
  gain : 0 < u.κ
  residual : u.ρ + drainCost Q u.R u.δ ≤ u.κ
  multiple : 380*u.κ*u.n*markLoss u.n u.k ≤ 1
  large : 350000 ≤ (L:ℝ)^12
  size : (Q:ℝ)*(L:ℝ)^3 ≤ (L:ℝ)^12
  weight : 1/η ≤ (L:ℝ)^12
  thin : Bound ((L:ℝ)^12) (((L:ℝ)^12)^24 * Real.exp (-(u.k:ℝ)/4)) 0

variable [NeZero L] {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ}

theorem moment_plan (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (h : Adequate u L Q m F η)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s Q m F) 0)
    (j : Axis) (c : Toss ι) :
    (fair ι).law.eval (fun d => self (q₃ j) (D.run d)^2) ≤
      fourthCost L u.W ((flow (q₃ j) univ ^ 2)^2) (baseMass s q₃ (D.run c) ^ 2) := by
  have ht := crowded_card hq univ
  rw [card_univ] at ht
  have hz := openingRisk_nn D η s Q m F
  have hm := small_terms h.large (ht.trans h.size) h.density h.weight hz ho h.thin
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (NeZero.pos L : 1 ≤ L)
  refine (gather_estimate D hb hf hq h.usual j h.positive h.density h.top h.levels h.dyadic
    h.small h.lower h.gain h.residual h.multiple).trans ?_
  exact h.allowed.affine ht hL _ (charge_pos _ _ _) (base_pos _ _ _) (base_charge D hf hq c)
    hz h.density hm

end Mott.Wind.Resolvent
