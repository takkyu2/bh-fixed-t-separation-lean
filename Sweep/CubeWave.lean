module

public import Sweep.ReserveScale
public import Sweep.SpaceShift

/-! # Lipschitz control of torus waves in the low-frequency region -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}

omit [NeZero L] in
theorem wave_cost (k x : Site L) (j : Axis) :
    ‖wave (Sweep.ahead x j) k - wave x k‖ ≤ Real.sqrt (gap k) := by
  rw [wave_ahead,← sub_one_mul,norm_mul,norm_wave,mul_one]
  apply Real.le_sqrt_of_sq_le
  rw [← step_square]
  exact single_le_sum (f := fun i => ‖stepSymbol i k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

omit [NeZero L] in
theorem wave_edge (k : Site L) (e : Edge L) :
    ‖wave (src e) k - wave (dst e) k‖ ≤ Real.sqrt (gap k) := by
  rcases e with ⟨x,j,_|_⟩ <;> simp only [src,dst,Bool.false_eq_true,↓reduceIte]
  all_goals first | exact wave_cost k x j | rw [norm_sub_rev]; exact wave_cost k x j

theorem wave_distance (k x y : Site L) :
    ‖wave x k - wave y k‖ ≤ separation x y * Real.sqrt (gap k) := by
  induction x using WellFounded.induction (measure (fun x => separation x y)).wf with
  | h x ih =>
    by_cases hx : x = y
    · subst x; simp
    obtain ⟨e,he,ht,_⟩ := step_toward hx
    change separation (dst e) y + 1 ≤ separation x y at ht
    have hf := ih (dst e) (show separation (dst e) y < separation x y from ht)
    have hg := wave_edge k e
    rw [he] at hg
    have h := dist_triangle (wave x k) (wave (dst e) k) (wave y k)
    simp only [dist_eq_norm_sub] at h
    refine (h.trans (add_le_add hg hf)).trans ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
      1 + separation (dst e) y ≤ separation x y)) (Real.sqrt_nonneg _)

theorem wave_offset (ha : a ≤ L) (hR : 6 * (a:ℝ) ≤ R)
    (hk : k ∈ low L R) (u : Site a) :
    1/2 ≤ (wave (offset L u) k).re := by
  have hp : R * Real.sqrt (gap k) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt (gap_nn _),one_pow]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg R)).trans
      (mem_filter.mp hk).2
  have hx := wave_distance k 0 (offset L u)
  rw [switch_wave 0,wave_zero] at hx
  have hs := offset_length ha (0:Site L) u
  rw [zero_add] at hs
  have he := (Complex.re_le_norm (1 - wave (offset L u) k)).trans (hx.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (Real.sqrt_nonneg _)))
  rw [Complex.sub_re,Complex.one_re,Nat.cast_mul,Nat.cast_ofNat] at he
  linarith only [he,hp,mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg (gap k))]

end Mott.Spatial
