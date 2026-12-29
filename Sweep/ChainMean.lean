module

public import Sweep.ChainHalf

/-! # Expectation of the open displacement and its update -/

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

def start (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (F : ℝ → ℝ) (x : X) :=
  ∑ y, walk K q n x y F

def carry (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) := start K q n (fun a => a)

theorem start_add (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (F G : ℝ → ℝ) (x : X) :
    start K q n (fun z => F z + G z) x = start K q n F x + start K q n G x := by
  simp only [start,walk_add K q n _ _ F G,sum_add_distrib]

theorem start_smul (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (c : ℝ) (F : ℝ → ℝ) (x : X) :
    start K q n (fun z => c * F z) x = c * start K q n F x := by
  simp only [start,walk_smul K q n _ _ c F,← mul_sum]

theorem start_mass (hk : Markov K) (q : X → ℝ) (n : ℕ) (x : X) (c : ℝ) :
    start K q n (fun _ => c) x = c := by
  simp only [start,walk_value,← mul_sum,(hk.slow_markov.pow n).2.1,mul_one]

theorem start_step (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) (F : ℝ → ℝ) (x : X) :
    start K q (n+1) F x =
      (start K q n F x + ∑ z, K x z * start K q n (fun a => F (q x + a)) z)/2 := by
  simp only [start,walk,← sum_div,sum_add_distrib,mul_sum]
  rw [sum_comm (f := fun y z => K x z * walk K q n z y (fun a => F (q x + a)))]

variable [DecidableEq X]

theorem carry_step (hk : Markov K) (q : X → ℝ) (n : ℕ) (x : X) :
    carry K q (n+1) x = (slow K *ᵥ carry K q n) x + q x/2 := by
  rw [carry,start_step]
  simp_rw [start_add K q n (fun _ => q x) (fun a => a),start_mass hk]
  rw [slow_apply]
  simp only [mul_add,sum_add_distrib,← sum_mul,hk.2.1,one_mul,carry,mulVec,dotProduct]
  ring

end Sweep.Chain
