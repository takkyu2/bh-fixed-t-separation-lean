module

public import Sweep.RationSource

/-! # Finite-range work is uniformly integrable on both copies of the environment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}

variable {c z : ℝ} (U : P.Potential n)


def losses (b : ℕ) (c z ε : ℝ) :=
  (1+2*((9*b:ℕ):ℝ))*deleteRate c z ε + (c/z+z*ε)

theorem revenue_loses (hf : (P.root n).eval (P.stress (P.answer n i)) ≤ c) (hz : 0 < z)
    (hb : b ≤ L) (u : Site L) (ε : ℝ) :
    (P.root n).loses (P.revenue n i b u) ε (losses b c z ε) := by
  apply (P.task_loses _ hf hz i hb u ε).sub
  intro a ha he
  refine le_trans ?_ (P.deleted_count _ hf ha he hz u)
  exact eval_mono _ fun x hx => mul_le_mul_of_nonneg_left (P.rebate_count i u x) (ha x hx).1

theorem revenue_match (h : Panel (P.root n) (record hd) G W)
    (hf : (P.root n).eval (P.stress (P.answer n i)) ≤ c) (hz : 0 < z)
    (hb : b ≤ L) (u : Site L) (he : 1-W.total ≤ ε) :
    |(P.root n).eval (P.revenue n i b u) -
      W.eval (fun y => (P.partLaw G hd y).eval (P.revenue n i b u))| ≤ losses b c z ε :=
  h.miss (P.revenue_loses hf hz hb u ε) (by rwa [P.normal])

theorem losses_small (c : ℝ) (b : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ ε : ℝ in 𝓝 0, losses b c z ε ≤ d := by
  let C := 1+2*((9*b:ℕ):ℝ)
  have hh : Tendsto (fun z : ℝ => losses b c z 0) atTop (𝓝 0) := by
    have h₁ := tendsto_const_nhds (x:=2*c) |>.div_atTop (tendsto_id (α:=ℝ))
    have h₂ := tendsto_const_nhds (x:=c) |>.div_atTop (tendsto_id (α:=ℝ))
    simpa [losses,deleteRate,C] using (h₁.const_mul C).add h₂
  obtain ⟨z,hz,hz'⟩ := ((eventually_gt_atTop (0:ℝ)).and (hh.eventually (gt_mem_nhds hd))).exists
  have he : Continuous (losses b c z) := by unfold losses deleteRate; fun_prop
  exact ⟨z,hz,(he.continuousAt.eventually (gt_mem_nhds hz')).mono fun _ h => le_of_lt h⟩

end Mott.Scene.Trial
