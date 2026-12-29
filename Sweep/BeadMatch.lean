module

public import Sweep.BeadCost

/-! # A signed comparison transferring both estimates along the same circuit -/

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


def overhead (L d : ℕ) := Lace.toll d ((Nat.log 2 L:ℝ)^2)

def margin (L d : ℕ) (X : ℝ) :=
  overhead L d * X + 3*(L:ℝ)^3*(Nat.log 2 L:ℝ)⁻¹

theorem overhead_nn (L d : ℕ) : 0 ≤ overhead L d :=
  zero_le_two.trans (Lace.toll_ge _ (sq_nonneg _))

theorem margin_nn (L d : ℕ) {X : ℝ} (h : 0 ≤ X) : 0 ≤ margin L d X :=
  add_nonneg (mul_nonneg (overhead_nn ..) h) (by positivity)

theorem margin_eval {Ω : Type} (μ : Weighted Ω) (h : μ.total = 1)
    (L d : ℕ) (X : Ω → ℝ) :
    μ.eval (fun ω => margin L d (X ω)) = margin L d (μ.eval X) := by
  unfold margin
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ h]

theorem margin_le (L d : ℕ) {X Y : ℝ} (h : X ≤ Y) : margin L d X ≤ margin L d Y :=
  add_le_add (mul_le_mul_of_nonneg_left h (overhead_nn ..)) le_rfl

open Sweep.Chain Mott.Wind.Scale
variable [NeZero L] {s : α → Site L} {q₃ : Axis → α → ℝ} {u : Cutoffs} {F : ℕ} {η : ℝ}

theorem joint (g : Window.Range L H Q m) (hz : 4096 ≤ Nat.log 2 L)
    (hz' : (Nat.log 2 L)^2 ≤ H)
    (hD : D.Built) (hf : Embedded D s q₃) (hq : Crowded s Q)
    (ha : Adequate u L Q m F η) (ht : u.N ≤ u.n) (hp : F ≤ L^3) (hr : η ≤ Window.coarse L H)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0)
    (Z : Fin p ↪ α) (hw : p = L^3) (σ : Toss ι → Wiring p)
    (hσ : ∀ c, SectionOf (D.run c) (σ c) Z) (t : ℝ) (hb : |b| ≤ 1)
    (d : ℕ) (j : Axis) (c : Toss ι) :
    let T := flow (q₃ j) univ ^ 2
    let A := baseMass s q₃ (D.run c)
    target D (g.sample α) Z (q₃ j) t b d -
      initial D Z (q₃ j) σ t b d (L^2) (L^3/Nat.log 2 L) ≤
      margin L d (Window.remainder L Q m H u T (T^2) A (A^2)) := by
  intro T A
  have hh (i) : label Z i ≤ ((L:ℝ)^3)⁻¹ := (label_one Z i).trans_eq (by rw [hw,Nat.cast_pow])
  have h₁ : (L:ℝ)^216 * Real.exp (-((Nat.log 2 L:ℝ)^2)) ≤ 1 := by
    simpa only [Nat.cast_pow] using
      (thin_log (H:=(Nat.log 2 L)^2) (le_refl 2) hz le_rfl).2
  have hi := g.sample_moment (sq_nonneg _) h₁ D hD hf hq ha ht hp hr ho
    (label_pos Z) hh (mass_le Z) d j c
  have h₂ := mul_le_mul hb hi (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul,abs_le] at h₂
  have h₃ := (fair ι).law.eval_mono fun y _ =>
    g.sample_deviation hq (by omega) hz' hw (hσ y) t
  rw [Weighted.eval_add,Weighted.const_eval _ (fair ι).total] at h₃
  unfold target initial distance margin overhead
  rw [blend,Weighted.paired_eval]
  dsimp only [T,A] at *
  linarith only [h₂.1,h₃]

end Mott.Wind.Resolvent.Bead
