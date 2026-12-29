module

public import Sweep.ChainScreen
public import Mott.Geodesic

/-! # Translation through a geodesic on the discrete torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {L R T : ℕ} [NeZero L] {a b c : Site L} {f : Site L → ℝ}

theorem square_triangle {Y : Type} (S : Finset Y) (u v : Y → ℝ) {d e C : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : 0 ≤ C)
    (hu : ∑ x ∈ S, u x ^ 2 ≤ d^2*C) (hv : ∑ x ∈ S, v x ^ 2 ≤ e^2*C) :
    (∑ x ∈ S, (u x + v x)^2) ≤ (d+e)^2*C := by
  have hh : (∑ x ∈ S, u x * v x) ≤ d*e*C := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (sum_mul_sq_le_sq_mul_sq S u v).trans ((mul_le_mul hu hv
      (sum_nonneg fun x _ => sq_nonneg _) (by positivity)).trans_eq (by ring))
  simp only [add_sq,sum_add_distrib, mul_assoc (2:ℝ),← mul_sum]
  linarith only [hu,hv,hh]

theorem translate_sep (x y u : Site L) :
    separation (u+x) (u+y) = separation x y := by
  rw [add_comm u x,add_comm u y]
  exact sum_congr rfl fun i _ => Mott.Circle.dist_shift _ _ _

theorem translate_ahead (x z : Site L) (i : Axis) :
    z + ahead x i = ahead (z+x) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [ahead,finRotate_apply,add_assoc]
  simp [ahead,h]

theorem edge_energy (f : Site L → ℝ) (e : Edge L) :
    ∑ z, (f (z + src e) - f (z + dst e))^2 ≤ grid f := by
  rcases e with ⟨x,i,t⟩
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ y, (f (ahead y j) - f y)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun y => (f (ahead y i) - f y)^2)]
  refine sum_le_sum fun z _ => ?_
  cases t <;> simp only [src,dst,Bool.false_eq_true,↓reduceIte,Equiv.coe_addRight,translate_ahead]
  all_goals linarith only

theorem shift_energy (f : Site L → ℝ) (a b : Site L) :
    ∑ z, (f (z+a) - f (z+b))^2 ≤ (separation a b:ℝ)^2 * grid f := by
  induction a using WellFounded.induction (measure (fun x => separation x b)).wf with
  | h a ih =>
    by_cases ha : a = b
    · subst a
      rw [show separation b b = 0 from Mott.sep_self b]
      simp
    obtain ⟨e,he,ht,_⟩ := Mott.step_toward ha
    change separation (dst e) b + 1 ≤ separation a b at ht
    have hx := ih (dst e) (show separation (dst e) b < separation a b from ht)
    have hy := edge_energy f e
    rw [show src e = a from he] at hy
    have h := square_triangle univ (fun z => f (z+a)-f (z+dst e))
      (fun z => f (z+dst e)-f (z+b)) zero_le_one (Nat.cast_nonneg _) (grid_pos f)
      (by simpa using hy) hx
    simp only [sub_add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show
        1 + separation (dst e) b ≤ separation a b by omega)) _) (grid_pos f))

end Sweep.Chain
