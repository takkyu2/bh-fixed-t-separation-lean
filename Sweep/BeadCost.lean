module

public import Sweep.BeadWindow
public import Sweep.FoldRough

/-! # A joint estimate for the retained mass and the winding moment on a switch circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Bead
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {p n m d k : ℕ} {x y : α} {f : Perm α}
  {P C : Finset α} {Z : Fin p ↪ α} {σ : Wiring p} {r t : ℝ}
open Spray

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (S : Spray α)
  {q : α → ℝ} {b : ℝ} {L Q H : ℕ}


def distance (Z : Fin p ↪ α) (t : ℝ) :=
  (blend ι S).eval fun a => error (D.run a.1) Z t (marks a.2)

def target (Z : Fin p ↪ α) (q : α → ℝ) (t b : ℝ) (d : ℕ) :=
  distance D S Z t + b*Lace.led D S (label Z) q d

def initial (Z : Fin p ↪ α) (q : α → ℝ) (σ : Toss ι → Wiring p)
    (t b : ℝ) (d j k : ℕ) :=
  (fair ι).law.eval (fun c => deviation j k t (σ c)) + b*Lace.moment D (label Z) q d

theorem moment_cap (Z : Fin p ↪ α) (hq : ∀ i, |q i| ≤ 1) (d : ℕ) :
    |Lace.moment D (label Z) q d| ≤ (Fintype.card α:ℝ)^4 := by
  refine ((fair ι).law.abs_eval _).trans (Weighted.eval_upper _ (fair _).total fun c _ =>
    le_trans ?_ (Window.self_ceiling (D.run c) hq))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C _ => ?_)
  obtain ⟨h₁,h₂⟩ := Lace.flow_unit (label_pos Z) (mass_le Z) C
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (cost_nonneg _ _) (pow_le_one₀ h₁ h₂)

theorem led_cap (Z : Fin p ↪ α) (hq : ∀ i, |q i| ≤ 1) (d : ℕ) :
    |Lace.led D S (label Z) q d| ≤ (Fintype.card α:ℝ)^4 := by
  have ht : (blend ι S).total = 1 := Weighted.paired_total _ (Coins.total _) (total _)
  refine ((blend ι S).abs_eval _).trans (Weighted.eval_upper _ ht fun a _ =>
    le_trans ?_ (Window.arc_ceiling (D.run a.1) (marks a.2) hq))
  have hh : 0 ≤ arcPower (D.run a.1) (marks a.2) q := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨h₁,h₂⟩ := Lace.flow_unit (label_pos Z) (mass_le Z) (kept D a)
  obtain ⟨h₃,h₄⟩ := Lace.excess_unit d
  change |flow (label Z) (kept D a)^d * (Lace.excess d * arcPower _ _ q)| ≤ _
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ h₁ h₂)).trans
    (mul_le_of_le_one_left hh h₄)

theorem cost_cap (Z : Fin p ↪ α) (hq : ∀ i, |q i| ≤ 1) (h : t ∈ Set.Icc (0:ℝ) 1)
    (hb : |b| ≤ 1) (σ : Toss ι → Wiring p) (d j k : ℕ) :
    target D S Z q t b d - initial D Z q σ t b d j k ≤ 3*(Fintype.card α:ℝ)^4 := by
  have ht : (blend ι S).total = 1 := Weighted.paired_total _ (Coins.total _) (total _)
  have h₁ : distance D S Z t ≤ (p:ℝ) :=
    Weighted.eval_upper _ ht fun a _ => error_cap h.1 h.2 _ _ _
  have h₂ : (p:ℝ) ≤ (Fintype.card α:ℝ)^4 := by
    have he := Fintype.card_le_of_injective Z Z.injective
    rw [Fintype.card_fin] at he
    exact_mod_cast he.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have h₃ : 0 ≤ (fair ι).law.eval (fun c => deviation j k t (σ c)) :=
    Weighted.eval_nonneg _ fun _ _ => deviation_nn ..
  have hh := mul_le_mul hb (led_cap D S Z hq d) (abs_nonneg _) zero_le_one
  have hi := mul_le_mul hb (moment_cap D Z hq d) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at hh hi
  unfold target initial
  linarith only [h₁,h₂,h₃,(abs_le.mp hh).2,(abs_le.mp hi).1]

end Mott.Wind.Resolvent.Bead
