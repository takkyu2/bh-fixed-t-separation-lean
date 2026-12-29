module

public import Sweep.Marked

/-! # Translation invariance at a finite mesh and a bound for the fraction of long orbits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512


variable {L J p : ℕ} [NeZero L] {h t r : ℝ}

omit [NeZero L] in
theorem shift_ahead (x a : Site L) (i : Axis) : ahead (x+a) i = ahead x i + a := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [ahead, Function.update_self, Pi.add_apply, finRotate_apply, add_right_comm]
  · simp only [ahead, Function.update_of_ne e, Pi.add_apply]

theorem shift_rate (r : ℝ) (x y a : Site L) :
    cubicRates L r (x + a) (y + a) = cubicRates L r x y := by
  simp only [cubicRates, traffic, Matrix.sum_apply]
  let e := (Equiv.addRight a).prodCongr (Equiv.refl (Axis × Bool))
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun b _ => ?_
  have hs : src (e b) = src b + a := by
    change src (b.1+a,b.2) = _
    simp only [src, shift_ahead]; split <;> rfl
  have hd : dst (e b) = dst b + a := by
    change dst (b.1+a,b.2) = _
    simp only [dst, shift_ahead]; split <;> rfl
  simp only [hs,hd,Matrix.single_apply,add_left_inj]

def slide (a : Site L) : Config (Site L) p ≃ Config (Site L) p :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.addRight a)

theorem shift_energy (h : ℝ) (x : Config (Site L) p) (a : Site L) :
    diagonalEnergy h (occupation (slide a x)) = diagonalEnergy h (occupation x) := by
  unfold diagonalEnergy
  rw [← Equiv.sum_comp (Equiv.addRight a)]
  refine sum_congr rfl fun b _ => ?_
  change atom h (number (occupation (fun i => x i + a)) (b+a)) = _
  simp only [number_eq_sum, add_left_inj]

theorem shift_slice (h t r : ℝ) (x y : Config (Site L) p) (a : Site L) :
    slice p h (cubicRates L r) t (slide a x) (slide a y) =
    slice p h (cubicRates L r) t x y := by
  rw [slice_apply,slice_apply,shift_energy,parallelStep,of_apply,of_apply]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  change ((if x i + a = y i + a then 1 else 0) + t * cubicRates L r (x i + a) (y i + a)) = _
  simp only [shift_rate,add_left_inj]

theorem shift_pow (J : ℕ) (h t r : ℝ) (x y : Config (Site L) p) (a : Site L) :
    (slice p h (cubicRates L r) t ^ J) (slide a x) (slide a y) =
      (slice p h (cubicRates L r) t ^ J) x y := by
  induction J generalizing y with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (slide a)]
    exact sum_congr rfl fun z _ => congrArg₂ (· * ·) (ih z) (shift_slice _ _ _ _ _ _)

theorem local_shift (J k : ℕ) (h t r : ℝ) (a b : Site L) :
    localTrace (slice p h (cubicRates L r) t ^ J) k (b+a) =
      localTrace (slice p h (cubicRates L r) t ^ J) k b := by
  unfold localTrace
  rw [← Equiv.sum_comp (slide a)]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun σ _ => congrArg₂ (· * ·) ?_ ?_
  · exact shift_pow _ _ _ _ x (x ∘ σ) a
  · change count k (b+a) (fun i => x i + a) σ = _
    simp only [count,add_left_inj]

theorem local_global (J k : ℕ) (h t r : ℝ) (b : Site L) :
    localTrace (slice (L^3) h (cubicRates L r) t ^ J) k b =
      traceMass (slice (L^3) h (cubicRates L r) t ^ J) k := by
  rw [← trace_avg, ← Equiv.sum_comp (Equiv.addLeft b)]
  simp only [Equiv.coe_addLeft, local_shift, sum_const, card_univ, site_card,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne L)) : ((L^3:ℕ):ℝ) ≠ 0)]

variable (P : MeshLaw (L^3) J (cubicRates L r) h t)

theorem density_le (k : ℕ) (A : Weighted (Site L)) (ha : A.total = 1) :
    P.law.eval (fun q => q.density k A) ≤
      traceMass (slice (L^3) h (cubicRates L r) t ^ J) k /
      symTrace (slice (L^3) h (cubicRates L r) t ^ J) := by
  unfold Tip.density
  rw [P.law.eval_swap A (fun q => q.member k)]
  apply A.eval_upper ha
  intro x _
  rw [← local_global J k h t r x]
  exact member_trace ((slice_anonymous _ _ _ _).pow _) (P.pos J) k x

open BoxGrid Atlas

set_option maxHeartbeats 750000 in
theorem mass_scarcity {H : ℕ} (ℓ : Layout H) (k : ℕ) :
    1 - scarcity (P.law.paired (unif (ℓ.Index 0))) k (ℓ.area L 0) ≤
      traceMass (slice (L^3) h (cubicRates L r) t ^ J) k /
      symTrace (slice (L^3) h (cubicRates L r) t ^ J) := by
  rw [scarcity, Weighted.paired_eval, P.law.eval_swap (unif (ℓ.Index 0))
    (fun q i => 1 - q.density k (ℓ.area L 0 i)), sub_le_comm]
  apply (unif (ℓ.Index 0)).eval_lower (unif_total _)
  intro i _
  rw [Weighted.eval_sub, Weighted.const_eval _ P.total]
  exact sub_le_sub_left (density_le P k (ℓ.area L 0 i) (boxLaw_total L _ _)) _

end Mott.Marked
