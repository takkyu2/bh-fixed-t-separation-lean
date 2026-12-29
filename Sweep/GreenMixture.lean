module

public import Sweep.GreenAverage

/-! # Moment domination for positive mixtures with bounded total weight -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} {R v g C D : ℝ}


variable {E : Type} [Fintype E] {b : E → ℝ} {p : ℕ}

theorem convex_sub (hb : ∀ e, 0 ≤ b e) (ht : ∑ e, b e ≤ 1) (f : E → ℝ) (hf : ∀ e, 0 ≤ f e)
    (p : ℕ) : (∑ e, b e * f e)^(p+1) ≤ ∑ e, b e * (f e)^(p+1) := by
  let u : Option E → ℝ := fun a => a.elim (1-∑ e, b e) b
  let g : Option E → ℝ := fun a => a.elim 0 f
  have hu : ∀ e ∈ univ, 0 ≤ u e := by
    rintro (_|e) _
    · exact sub_nonneg.mpr ht
    exact hb _
  have hs : ∑ e, u e = 1 := by simp [u,Fintype.sum_option]
  have hg : ∀ e ∈ univ, g e ∈ Set.Ici (0:ℝ) := by
    rintro (_|e) _
    · exact le_rfl
    exact hf _
  have h := (convexOn_pow (p+1)).map_sum_le hu hs hg
  simpa only [u,g,Fintype.sum_option,Option.elim_none,Option.elim_some,smul_eq_mul,mul_zero,
    zero_add,zero_pow (Nat.succ_ne_zero p)] using h

theorem convex_bound (hv : 0 ≤ v) (hg : 0 ≤ g)
    (hb : ∀ e, 0 ≤ b e) (ht : ∑ e, b e ≤ 1) (F : E → Cost L)
    (hf : ∀ e n w, 0 ≤ F e n w)
    (hc : 0 ≤ C) (h : ∀ e, Within v g (fun n w => F e n w ^ (p+1)) C) :
    Within v g (fun n w => (∑ e, b e * F e n w)^(p+1)) C := by
  have hh := within_sum univ (fun e => (h e).scale (hb e))
  have he : ∑ e, b e * C ≤ C := by
    rw [← sum_mul]
    exact mul_le_of_le_one_left hc ht
  refine (hh.weaken he).dominate hv hg (fun n w => pow_nonneg
    (sum_nonneg fun e _ => mul_nonneg (hb e) (hf _ _ _)) _) ?_
  exact fun n w => convex_sub hb ht _ (fun e => hf e n w) p

theorem mix_bound {T : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g) (hp : 0 < T)
    (hb : ∀ e, 0 ≤ b e) (ht : ∑ e, b e ≤ T) (F : E → Cost L)
    (hf : ∀ e n w, 0 ≤ F e n w)
    (hc : 0 ≤ C) (h : ∀ e, Within v g (fun n w => F e n w ^ (p+1)) C) :
    Within v g (fun n w => (∑ e, b e * F e n w)^(p+1)) (T^(p+1) * C) := by
  have ht' : ∑ e, b e / T ≤ 1 := by rw [← sum_div,div_le_one hp]; exact ht
  have hh := (convex_bound hv hg (fun e => div_nonneg (hb e) hp.le) ht' F hf hc h).scale
    (pow_nonneg hp.le (p+1))
  simpa only [← mul_pow,mul_sum,← mul_assoc,mul_div_cancel₀ _ hp.ne',
    mul_div_cancel_left₀ _ hp.ne'] using hh

end Sweep.Current
