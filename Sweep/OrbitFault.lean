module

public import Sweep.OrbitPay

/-! # The per-label and aggregate error under the independent switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}

variable {G₀ : ℕ → Node → Prop} {D : Node → Prop} {o w : Node} {z₀ : Port p N M}
  {h : ℝ} {f : Port p N M → ℝ}


variable {q l r j₀ a₀ : ℕ}
  {u : Occ (Site L) q} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}
  [Fintype ι] [NeZero L] [NeZero m]
  {Q : Finset (Port p N M)} {w₀ : Fin q → ℝ} {t η fee cap : ℝ}

variable (h₀ : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀) (W : Scope ℓ m j₀ k n r l δ)
    (hP : P ⊆ Q) (ho : OnCuts Q)

variable {loc : ℝ}
open Marked

def bill (ℓ : Layout H) (j₀ n : ℕ) (A₀ : Fin m → Point → Prop)
    (u : Occ (Site L) q) (a₀ : ℕ) (s : Site L) :=
  (crowd u (radius ℓ j₀ n) s:ℝ)/a₀ + 3*fog ℓ j₀ n A₀ (coords s)

def weather (ℓ : Layout H) (j₀ n : ℕ) (A₀ : Fin m → Point → Prop)
    (u : Occ (Site L) q) (a₀ : ℕ) (w₀ : Fin q → ℝ) :=
  ∑ i, |w₀ i| * bill ℓ j₀ n A₀ u a₀ (place u i)

def limited (u : Occ (Site L) q) (w₀ : Fin q → ℝ) (R : ℕ) (loc : ℝ) :=
  ∀ v, ∑ i, |w₀ i| * flag (Near R (coords (place u i)) v) ≤ loc

include h₀ W hP ho

theorem fault_one (ha : 0 < a₀) (i : Fin q) :
    (fair ι).law.eval (fun c => B₀.faults ℓ A₀ Q Z₀ k r a₀ σ c i) ≤
      bill ℓ j₀ n A₀ u a₀ (place u i) + (δ + 3*ℓ.noise j₀ n (ε^3)) +
        2 * ∑ v ∈ Q, flag (Near (radius ℓ j₀ n) (coords (place u i)) (B₀.homeAt v)) := by
  unfold faults
  rw [Weighted.eval_add,Weighted.eval_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (unreachable h₀ W hP ho i) zero_le_two)
    (unseen h₀ W hP ho i ha)).trans_eq (by unfold bill; ring)

set_option maxHeartbeats 800000 in
theorem fault_all (ha : 0 < a₀) (hb : ∑ i, |w₀ i| ≤ cap)
    (hl : limited u w₀ (radius ℓ j₀ n) loc) :
    (fair ι).law.eval (fun c => ∑ i, |w₀ i| * B₀.faults ℓ A₀ Q Z₀ k r a₀ σ c i) ≤
      weather ℓ j₀ n A₀ u a₀ w₀ + cap * (δ + 3*ℓ.noise j₀ n (ε^3)) + 2*loc*Q.card := by
  rw [Weighted.eval_sum _ univ (fun i c => |w₀ i| * B₀.faults ℓ A₀ Q Z₀ k r a₀ σ c i)]
  simp_rw [Weighted.eval_mul]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (fault_one h₀ W hP ho ha i)
    (abs_nonneg (w₀ i))).trans ?_
  simp only [mul_add,sum_add_distrib]
  have hn := ℓ.noise_nonneg j₀ n (pow_nonneg h₀.both.costs.positive.le 3)
  have hd := W.delta
  refine add_le_add (add_le_add_right ?_ _) ?_
  · rw [← sum_mul,← sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hb hd.le)
      (mul_le_mul_of_nonneg_right hb (by positivity))
  simp only [mul_left_comm _ (2:ℝ),← mul_sum]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (s := Q) fun v _ => hl (B₀.homeAt v)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

end Stack
end Atlas
end Mott
