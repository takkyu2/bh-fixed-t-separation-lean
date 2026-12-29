module

public import Sweep.LoadClips
public import Sweep.ParcelStock

/-! # The occupation at the time cut of the positive physical mesh law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

variable (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ)))


variable [NeZero K] [NeZero L] {c : ℝ}
    (H : Dilute (cubicGraph L) K n m (cubicRates L r) (w/((n+1:ℕ):ℝ)))
    (hh : |h| ≤ 1/8) (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) (w/((n+1:ℕ):ℝ)) h = 0)
    (hp : L^3 ≤ K) (he : Real.exp (-(R:ℝ)) ≤ ε)
    (hs : sized L m (((m+1:ℕ):ℝ)*w) ε)

def clipped (c t : ℝ) := min t c / c

theorem clipped_unit (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    clipped c t ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg (le_min ht hc.le) hc.le,(div_le_one hc).mpr (min_le_right _ _)⟩

omit [NeZero L] in
theorem pop_local (hc : 0 < c) (x : Site L) :
    (catalog (cubicGraph L) K n m).Local (sheet m (ball x 0))
      (fun A => clipped c (pop x A)) := by
  refine ⟨fun _ => clipped_unit hc (Nat.cast_nonneg _),fun A B he => ?_⟩
  unfold pop
  exact congrArg (fun n : ℕ => clipped c n)
    (loads_congr (j := 0) (x := x) (fun p hp =>
      he p ⟨(0,x),mem_product.mpr ⟨mem_univ _,mem_ball.mpr (by simp)⟩,hp⟩) 0)

include H hh hz hp hs

omit [NeZero L] in
theorem exp_site (x : Site L) :
    P.law.eval (fun q => Real.exp (number q.1 x)) ≤ popCost (compareCost m (((m+1:ℕ):ℝ)*w)) := by
  have hr := ratio_center H hh hz (by rw [elapsed_eq]; exact hs)
  rw [elapsed_eq] at hr
  unfold number
  rw [initial_law P hp h (fun v => Real.exp (v x))]
  exact marked_exp H hh x (compareCost_pos _ _).le hr

include he in
theorem clipped_pair (hc : 0 < c) (hl : width R ≤ L) (x y : Site L) :
    P.law.eval (fun q => clipped c (number q.1 x) * clipped c (number q.1 y)) ≤
      P.law.eval (fun q => clipped c (number q.1 x)) *
        P.law.eval (fun q => clipped c (number q.1 y)) +
      mismatch m 0 0 (((m+1:ℕ):ℝ)*w) ε + compareCost m (((m+1:ℕ):ℝ)*w) *
        flag (separation x y ≤ 2*R+1) := by
  have hv := two_clips (pop_local hc) H hl (Nat.zero_le _) hh hz he
    (by rw [elapsed_eq]; exact hs) 0 x y
  simp only [elapsed_eq,Nat.zero_add,Nat.cast_zero,neg_zero] at hv
  unfold number
  rw [initial_law P hp h (fun v => clipped c (v x) * clipped c (v y)),
    initial_law P hp h (fun v => clipped c (v x)),
    initial_law P hp h (fun v => clipped c (v y))]
  exact hv

end Mott.Tags
