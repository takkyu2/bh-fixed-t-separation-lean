module

public import Sweep.CancelShare

/-! # Averaging each weighted pair over its two orientations without changing its mean -/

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


def arcCost (f : Perm α) (P : Finset α) (q : α → ℝ) (x y : α) :=
  arc f P q x^2 + arc f P q y^2

def signalCost (f : Perm α) (P : Finset α) (q : α → ℝ) (z : α) :=
  signal f P q z ^ 2 + signal f P q (mate D z) ^ 2

def jointSignal (P : Finset α) (q : α → ℝ) (n : ℕ) (x y : α) (c : Toss ι) :=
  ∑ z, flag (encounter D P n x y z c) * signalCost D (D.run c) P q z

def dampedPair (P U : Finset α) (q : α → ℝ) (n : ℕ) (Λ : ℝ) (x y z : α) (c : Toss ι) :=
  conductance D P U n Λ x y z c *
    (signedPair (D.run c) P q x y + signedPair (D.run (twistInput D z c)) P q x y) / 2

def pairRemainder (P U : Finset α) (q : α → ℝ) (n : ℕ) (Λ : ℝ) (x y : α) (c : Toss ι) :=
  (1 - intensity D P U n Λ x y c) * signedPair (D.run c) P q x y +
    ∑ z, dampedPair D P U q n Λ x y z c

theorem damped_eval (hb : D.Built) (h : P ⊆ U)
    (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (q : α → ℝ) (n : ℕ) (Λ : ℝ) (z : α) :
    (fair ι).law.eval (dampedPair D P U q n Λ x y z) =
    (fair ι).law.eval (fun c => conductance D P U n Λ x y z c * signedPair (D.run c) P q x y) := by
  let a := fun c => conductance D P U n Λ x y z c * signedPair (D.run c) P q x y
  have he (c) : dampedPair D P U q n Λ x y z c = 2⁻¹ * (a c + a (twistInput D z c)) := by
    unfold dampedPair a
    rw [conductance_symmetric D hb h hx hy hn]
    ring
  simp_rw [show dampedPair D P U q n Λ x y z = _ from funext he]
  rw [Weighted.eval_mul,Weighted.eval_add,twist_average]
  change 2⁻¹ * ((fair ι).law.eval a + (fair ι).law.eval a) = (fair ι).law.eval a
  ring

theorem pair_eval (hb : D.Built) (h : P ⊆ U) (hx : x ∈ P) (hy : y ∈ P)
    (hn : x ≠ y) (q : α → ℝ) (n : ℕ) (Λ : ℝ) :
    (fair ι).law.eval (pairRemainder D P U q n Λ x y) =
    (fair ι).law.eval (fun c => signedPair (D.run c) P q x y) := by
  unfold pairRemainder
  rw [Weighted.eval_add,Weighted.eval_sum]
  simp only [damped_eval D hb h hx hy hn]
  rw [← Weighted.eval_sum,← Weighted.eval_add]
  refine Weighted.eval_congr _ fun c _ => ?_
  rw [← sum_mul,intensity]; ring

end Mott.Wind.Resolvent
