module

public import Sweep.ReadNoise

/-! # Local dependence and conditional independence of observations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}

variable [NeZero L] {f : Survey R K n m → ℝ}


theorem observe_reads (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) :
    Reads (unif (Noise L K n m)) R (observe hl hk cal f) := by
  intro u ξ _
  refine ⟨fun A => hf _,fun A B he => ?_⟩
  exact congrArg f (survey_local hk cal hl he (fun _ _ => rfl))

theorem observe_sep (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (f : Survey R K n m → ℝ) :
    Separate (unif (Noise L K n m)) R (observe hl hk cal f) := by
  intro x y hd A
  have hb : Disjoint (ball x R) (ball y R) := by
    refine disjoint_left.mpr fun z hx hy => ?_
    have h₁ := mem_ball.mp hx
    have h₂ := (sep_symm _ _).trans_le (mem_ball.mp hy)
    have h₃ := sep_triangle x z y
    omega
  have hi (u : Site L) (a b : Noise L K n m) (h : ∀ z ∈ ball u R, a z = b z) :
      observe hl hk cal f u (A,a) = observe hl hk cal f u (A,b) :=
    congrArg f (survey_local (A := A) (A' := A) hk cal hl (fun _ _ => .rfl) h)
  exact noise_split (G := Dice K n m) hb (fun a => observe hl hk cal f x (A,a))
    (fun a => observe hl hk cal f y (A,a)) (hi x) (hi y)

end Mott.Spatial
