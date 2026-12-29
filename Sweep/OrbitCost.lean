module

public import Sweep.OrbitVisit
public import Sweep.OrbitSmall

/-! # Paying linearly for an exceptional number of probes -/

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


def unitCost (ℓ : Layout H) (m M r : ℕ) (δ : ℝ) :=
  budget ℓ m M δ / (r*δ^2)

theorem unit_nonneg (ℓ : Layout H) (m M r : ℕ) (δ : ℝ) :
    0 ≤ unitCost ℓ m M r δ := by
  have := ℓ.nonneg
  unfold unitCost budget; positivity

include h₀ W ho in
theorem field_cost (T : Finset (Port p N M)) (c : Toss ι) :
    ∃ a : ℝ, |a| ≤ 1 ∧ ∀ v, |B₀.response Q T c v - a * flag (Live (B₀.machine.run c) Q v)| ≤
      (2 * slack m M δ + unitCost ℓ m M r δ * Q.card) +
        2 * flag (¬B₀.Reachable ℓ A₀ Q c k r v) := by
  by_cases hh : budget ℓ m M δ * Q.card < r * δ^2
  · have hf : B₀.OrderedTags := h₀.tags
    have hm : 0 < M := by have := h₀.both.long; have := h₀.both.costs.duration; omega
    obtain ⟨a,ha,hv⟩ := field ho h₀.line W.small.pad hm hf W.depth
      (⟨W.delta.le,W.weight,hh⟩ : Spacious ℓ m M k r Q.card δ) (0 : Fin m) T c
    exact ⟨a,ha,fun v => (hv v).trans (add_le_add_left (le_add_of_nonneg_right
      (mul_nonneg (unit_nonneg _ _ _ _ _) (Nat.cast_nonneg _))) _)⟩
  have hd := W.delta
  have hr := W.many
  have hb : 1 ≤ unitCost ℓ m M r δ * Q.card := by
    rw [unitCost,div_mul_eq_mul_div]
    exact (one_le_div (by positivity)).mpr (not_lt.mp hh)
  refine ⟨0,by simp,fun v => ?_⟩
  rw [zero_mul,sub_zero]
  have hs : 0 ≤ slack m M δ := by unfold slack; positivity
  exact (B₀.response_abs _ _ _ _).trans
    (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) hb)
      (mul_nonneg zero_le_two (flag_nonneg _)))

theorem charge_one {a b v d : ℝ} {U J F : Prop} (hj : J → F)
    (ha : |a| ≤ 1) (hv : |v - a*flag U| ≤ d) :
    b*v ≤ a*(b*flag J) + |b| * (d + flag (J ∧ ¬U) + (flag F - flag J) + flag (U ∧ ¬F)) := by
  have he : |flag U - flag J| ≤ flag (J ∧ ¬U) + (flag F - flag J) + flag (U ∧ ¬F) := by
    by_cases h : U <;> by_cases h' : J <;> by_cases h'' : F <;>
      first | exact (h'' (hj h')).elim | norm_num [flag,h,h',h'']
  have hr : |a*flag U - a*flag J| ≤ flag (J ∧ ¬U) + (flag F - flag J) + flag (U ∧ ¬F) := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans he
  have hu := (abs_sub_le v (a*flag U) (a*flag J)).trans (add_le_add hv hr)
  have hh := le_abs_self (b * (v - a * flag J))
  rw [abs_mul] at hh
  linarith only [hh.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))]

end Stack
end Atlas
end Mott
