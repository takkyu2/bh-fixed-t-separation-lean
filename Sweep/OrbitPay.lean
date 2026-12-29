module

public import Sweep.OrbitCost

/-! # Separating mass fluctuations, threshold errors and probe errors -/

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


def motion (w₀ : Fin q → ℝ) (a a₀ : ℕ) (γ : Wiring q) :=
  |∑ i, w₀ i * flag (Long a₀ γ i)| +
    ∑ i, |w₀ i| * (flag (Long a γ i) - flag (Long a₀ γ i))

def faults (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (Q : Finset (Port p N M)) (Z₀ : Fin q ↪ Port p N M)
    (k r a₀ : ℕ) (σ : Toss ι → Wiring q) (c : Toss ι) (i : Fin q) :=
  2 * flag (¬B₀.Reachable ℓ A₀ Q c k r (Z₀ i)) +
    flag (Long a₀ (σ c) i ∧ ¬Live (B₀.machine.run c) Q (Z₀ i))

theorem motion_pos (w₀ : Fin q → ℝ) (ha : a ≤ a₀) (γ : Wiring q) :
    0 ≤ motion w₀ a a₀ γ :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (sub_nonneg.mpr (flag_mono fun h => long_mono h ha)))

include h₀ W ho

set_option maxHeartbeats 1000000 in
theorem pay (ha : a ≤ a₀) (hw : ∀ i, |w₀ i| ≤ η) (hc : 0 ≤ η)
    (hu : ∑ i, |w₀ i| ≤ cap) (T : Finset (Port p N M)) (c : Toss ι) :
    B₀.signal Z₀ w₀ Q T c ≤ motion w₀ a a₀ (σ c) +
      (∑ i, |w₀ i| * B₀.faults ℓ A₀ Q Z₀ k r a₀ σ c i) +
      cap * (2 * slack m M δ + unitCost ℓ m M r δ * Q.card) + a*η*Q.card := by
  obtain ⟨b,hb,hv⟩ := field_cost h₀ W ho T c
  let D := 2*slack m M δ + unitCost ℓ m M r δ * Q.card
  have hd : 0 ≤ D := by
    have := unit_nonneg ℓ m M r δ
    have := W.delta
    unfold D slack; positivity
  let F (i : Fin q) := Live (B₀.machine.run c) Q (Z₀ i)
  have hi (i) : w₀ i * B₀.response Q T c (Z₀ i) ≤
      b*(w₀ i * flag (Long a₀ (σ c) i)) +
      |w₀ i| * (flag (Long a (σ c) i) - flag (Long a₀ (σ c) i)) +
      |w₀ i| * B₀.faults ℓ A₀ Q Z₀ k r a₀ σ c i +
      |w₀ i| * D + |w₀ i| * flag (F i ∧ ¬Long a (σ c) i) := by
    refine (charge_one (fun h : Long a₀ (σ c) i => long_mono h ha) hb
      (b := w₀ i) (hv (Z₀ i))).trans_eq ?_
    unfold faults F D
    ring
  have hh := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← sum_mul] at hh
  refine hh.trans (add_le_add (add_le_add (add_le_add_left ?_ _)
    (mul_le_mul_of_nonneg_right hu hd)) (Spray.short_live (h₀.section_exact c) hw hc Q a))
  exact add_le_add_left ((le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hb)) _

end Stack
end Atlas
end Mott
