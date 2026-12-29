module

public import Sweep.ChainBridge

/-! # Joining two independent pieces of a bridge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

variable {q : X → ℝ} {F G : ℝ → ℝ}

def travel (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (x : X) :=
  ∑ y, walk K q n x y (fun a => a^2)

def cost (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) := ∑ x, travel K q n x

variable [DecidableEq X]

theorem bridge_half (hk : Markov K) (q : X → ℝ)
    (hn : ∀ x y, (slow K ^ n) x y ≤ a) (hm : ∀ x y, (slow K ^ m) x y ≤ a)
    (x z : X) :
    walk K q n x z (fun t => walk K q m z x (fun u => (t+u)^2)) ≤
      2*a*walk K q n x z (fun t => t^2) + 2*a*walk K q m z x (fun u => u^2) := by
  have hh (t : ℝ) : walk K q m z x (fun u => (t+u)^2) ≤
      (2*a*t^2) + 2*walk K q m z x (fun u => u^2) := by
    refine (walk_mono hk _ _ _ _ (G := fun u => 2*t^2 + 2*u^2)
      (fun u => by linarith only [sq_nonneg (t-u)])).trans ?_
    rw [walk_add K q m z x (fun _ => 2*t^2) (fun u => 2*u^2),walk_value,walk_smul]
    linarith only [mul_le_mul_of_nonneg_left (hm z x) (sq_nonneg t)]
  refine (walk_mono hk q n x z hh).trans ?_
  rw [walk_add K q n x z (fun t => 2*a*t^2) (fun _ => 2*walk K q m z x (fun u => u^2)),
    walk_value,walk_smul]
  linarith only [mul_le_mul_of_nonneg_left (hn x z)
    (walk_pos hk q m z x (F := fun u => u^2) (fun _ => sq_nonneg _))]

theorem bridge_join (hk : Markov K) (q : X → ℝ)
    (hn : ∀ x y, (slow K ^ n) x y ≤ a) (hm : ∀ x y, (slow K ^ m) x y ≤ a) :
    bridge K q (n+m) ≤ 2*a * (cost K q n + cost K q m) := by
  unfold bridge
  simp_rw [walk_append K q n m]
  refine (sum_le_sum fun x _ => sum_le_sum fun z _ => bridge_half hk q hn hm x z).trans_eq ?_
  simp only [cost,travel,sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun x z => walk K q m z x (fun u => u^2)),mul_add]

end Sweep.Chain
