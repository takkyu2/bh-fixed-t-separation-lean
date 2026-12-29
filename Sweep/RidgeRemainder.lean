module

public import Sweep.RidgeJoin

/-! # Matching the Fourier coefficients of the large-time remainder exactly -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

open Bose

def stages (d : ℝ) (j : ℕ) := rate d ^ (j+1)

def difference (M : Matrix X X ℝ) (d : ℝ) (q : X → ℝ) (x : X) :=
  q x * (M x x - 1 - principal X d)

def remainder (K M : Matrix X X ℝ) (d : ℝ) (Q L : ℕ) (q : X → ℝ) : X → ℝ :=
  difference M d q - packet K q (range (window Q L)) (stages d)

omit [NeZero L] in
theorem packet_fourier (K : Matrix X X ℝ) (d : ℝ) (s : X → Site L)
    (q : X → ℝ) (n : ℕ) (k : Site L) :
    (∑ x, (packet K q (range n) (stages d) x:ℂ) * wave (s x) k) =
      shortTrace K d n (waveCharge s (fun x => q x) k) := by
  simp only [packet,shortTrace,testTrace,waveCharge,stages,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

omit [NeZero L] in
theorem long_fourier (K M : Matrix X X ℝ) (d : ℝ) (s : X → Site L)
    (q : X → ℝ) (Q : ℕ) (k : Site L) :
    Current.spectrum (collect s (fun x => remainder K M d Q L q x)) k =
      longError K M d Q L (waveCharge s (fun x => q x) k) := by
  rw [score_spectrum,longError]
  simp only [remainder,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib,packet_fourier]
  congr 1
  simp only [difference,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,testTrace,
    waveCharge,Matrix.sub_apply,Matrix.one_apply_eq,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Sweep.Chain
