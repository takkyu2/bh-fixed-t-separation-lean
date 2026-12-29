module

public import Sweep.WaveTensor
public import Mott.Walker

/-! # Single-coordinate hops on plane waves -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def shiftSite (i : Axis) : Equiv.Perm (Site L) where
  toFun x := ahead x i
  invFun x := Mott.behind x i
  left_inv x := Mott.behind_ahead x i
  right_inv x := Mott.ahead_behind x i

def wave (x k : Site L) := tensor Axis (rootWave L) x k

theorem wave_ahead (x k : Site L) (i : Axis) :
    wave (ahead x i) k = cis (angle (k i)) * wave x k := by
  simp only [wave,tensor,Matrix.of_apply,rootWave]
  rw [← mul_prod_erase _ _ (mem_univ i)]
  conv_rhs => rw [← mul_prod_erase _ _ (mem_univ i)]
  unfold ahead
  rw [Function.update_self,cis_rotate,mul_comm _ (cis (angle (k i))),mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem wave_behind (x k : Site L) (i : Axis) :
    wave (Mott.behind x i) k = cis (-angle (k i)) * wave x k := by
  have he : ahead (Mott.behind x i) i = x := Mott.ahead_behind _ _
  conv_rhs => rw [← he,wave_ahead,cis_neg,inv_mul_cancel_left₀ (cis_ne _)]

theorem wave_update (x k : Config L) (a : Site L) (j : Label L) (c : ℂ)
    (ha : wave a (k j) = c * wave (x j) (k j)) :
    fourier L (Function.update x j a) k = c * fourier L x k := by
  change (∏ l, wave ((Function.update x j a) l) (k l)) = c * ∏ l, wave (x l) (k l)
  rw [← mul_prod_erase _ _ (mem_univ j)]
  conv_rhs => rw [← mul_prod_erase _ _ (mem_univ j)]
  rw [Function.update_self,ha,mul_assoc]
  congr 2
  exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]

def localAngle (i : Axis) (t : ℝ) (k : Site L) (j : Axis) :=
  angle (k j) + if j = i then t else 0

def dispersion (i : Axis) (t : ℝ) (k : Site L) :=
  ∑ j, 2 * Real.cos (localAngle i t k j)

theorem edge_wave (i : Axis) (t : ℝ) (x k : Config L) (l : Label L) :
    (∑ e : Edge L, if x l = src e then
      cis (t * signStep e i) * fourier L (Function.update x l (dst e)) k else 0) =
        (dispersion i t (k l):ℂ) * fourier L x k := by
  simp only [Edge,Fintype.sum_prod_type,Fintype.sum_bool,dispersion,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (z : Site L) : x l = ahead z j ↔ Mott.behind (x l) j = z :=
    ((shiftSite j).symm_apply_eq).symm
  simp only [src,dst,Bool.false_eq_true,↓reduceIte,he,sum_add_distrib,sum_ite_eq,mem_univ,
    wave_update _ _ _ _ _ (wave_ahead _ _ _),wave_update _ _ _ _ _ (wave_behind _ _ _)]
  rw [← cis_cos]
  simp only [signStep,localAngle,Bool.false_eq_true,↓reduceIte]
  by_cases h : j = i <;> simp only [h,↓reduceIte,Int.cast_zero,Int.cast_one,Int.cast_neg,
    mul_neg,mul_one,mul_zero,neg_add_rev,cis_sum,add_zero,cis_zero] <;> ring

end Bose
end Sweep
