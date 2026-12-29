module

public import Sweep.OuterSwap

/-! # Green function for a single new cycle with exterior weights -/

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




theorem blend_reverse (f : Toss ι × Toss α → ℝ) :
    (blend ι S).eval f = S.law.eval fun y => (fair ι).law.eval fun c => f (c,y) := by
  rw [blend,Weighted.paired_eval]
  exact Weighted.eval_swap _ _ (fun c y => f (c,y))

theorem exterior_mix (hb : D.Built) {w : Toss ι → ℝ} (hw : Exterior D B w)
    (F : Finset α → Finset α) :
    let A := blend ι S
    let e := fun a : Toss ι × Toss α => flag (mesh (D.run a.1) (F (marks a.2)) = B)
    A.eval (fun a => w a.1 * e a) * portion D S B =
      A.eval e * A.eval (fun a => w a.1 * flag (kept D a = B)) := by
  dsimp only [portion,kept]
  simp only [blend_reverse]
  rw [← Weighted.eval_right,← Weighted.eval_right]
  refine Weighted.eval_congr _ fun y _ => ?_
  rw [← Weighted.eval_mul,← Weighted.eval_mul]
  exact Weighted.eval_congr _ fun u _ => exterior_product D hb hw (F (marks y)) (marks u)

theorem exterior_trace (hb : D.Built) (hs : Covers D S) (hz : z ∈ B)
    {w : Toss ι → ℝ} (hw : Exterior D B w) :
    (blend ι S).eval (fun a => w a.1 * lost (D.run a.1) B (marks a.2) (source z)) =
      kernelTrace D S B (source z) *
        (blend ι S).eval (fun a => w a.1 * flag (kept D a = B)) := by
  by_cases hp : 0 < portion D S B
  swap
  · simp only [(absent D S hs hp _ (source z)).1,(absent D S hs hp _ (source z)).2,
      mul_zero,Weighted.eval_const,zero_mul]
  apply mul_right_cancel₀ hp.ne'
  rw [mul_right_comm (kernelTrace _ _ _ _),mul_comm (kernelTrace _ _ _ _),
    integrated_trace D S hs]
  simp only [lost_source hz,mul_sub,Weighted.eval_sub,sub_mul]
  exact congrArg₂ (· - ·) (exterior_mix D S hb hw (insert z)) (exterior_mix D S hb hw id)

theorem lost_flag (hz : z ∈ B) (f : Perm α) (P : Finset α) :
    lost f B P (source z) = flag (mesh f (insert z P) = B ∧ z ∉ mesh f P) := by
  rw [lost_source hz]
  by_cases h : z ∈ mesh f P
  · rw [add_live h,sub_self,flag_zero (fun he => he.2 h)]
  have hn : mesh f P ≠ B := fun he => h (he.symm ▸ hz)
  simp [flag,h,hn]

end Mott.Wind.Resolvent
