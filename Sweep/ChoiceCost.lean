module

public import Sweep.ChoiceFilm

/-! # Uniform mean-square control of a translated bounded local function -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial
variable {τ : Type} {L K n m d : ℕ} [NeZero K] [NeZero L] [Fintype τ] {r w ρ : ℝ}
  {B : Book τ L K n m (L^3) d} {cal : Calendar τ m d}
  (hr : 0 ≤ r) (hw : 0 ≤ w) (hp : 0 < ρ) (hu : ρ ≤ 1/2)

variable (cal : Calendar τ m d) (hk : 2 ≤ K) (hl : 3 ≤ L) (hs : L^3 ≤ K)
  {s : ℝ} (U : MeshSize s r w m)

open Patch
variable {R : ℕ} (hd : width R ≤ L)



open Spatial.Bands Catalogue
variable {f : Spatial.Survey R K n m → ℝ} {b q : ℕ}
set_option exponentiation.threshold 200000


include U in
theorem mix_origin (hv : largeEnough m (((m+1:ℕ):ℝ)*w) (rootVol L))
    (hq : 5 ≤ q) (hm : m+1 ≤ q) (hj : R ≤ q^6006)
    (hc : reserveCost m (((m+1:ℕ):ℝ)*w) ≤ q) (hL : q^100000 ≤ L)
    (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) :
    ∃ c : ℝ, (rooted hr hw hp hu cal hk hl hs n).eval
      (fun x => block (blockSize q) (fun y => f (record hd y) - c) x ^ 2) * (q:ℝ)^1000 ≤ 1 := by
  have H := cubic_dilute (K := K) (n := n) (m := m) hl hr
    (U.small.trans (strength_le U.upper)) U.lower
  obtain ⟨μ,hμ,hz⟩ := H.center hk
  let W := (grand H μ).paired (unif (Book.Noise L K n m))
  refine ⟨W.eval (observe hd hk cal f 0),?_⟩
  rw [rooted,Weighted.paired_eval,← Weighted.eval_right]
  refine Weighted.eval_upper _ (unif_total _) fun x _ => ?_
  obtain ⟨_,hg,h₁,h₂⟩ := margin_width hq hj hL
  rw [← elapsed_eq n] at hv
  have he := filled_smooth H hg hμ hz hv (rootVol_sq _) (by unfold blockSize; positivity) h₁ h₂
    (unif_total _) (observe_reads hd hk cal hf) (observe_sep hd hk cal f) x
  simp only [grand_origin H hd hk cal f μ,elapsed_eq] at he
  unfold block
  rw [window_variance hr hw hp hu cal hk hl hs hd f (blockSize q) x _ H hμ U]
  exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le he) (by positivity)).trans
    (root_power hq hm hj hc)

end Mott.Scene
