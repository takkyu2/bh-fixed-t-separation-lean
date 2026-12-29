module

public import Sweep.ParcelShift
public import Sweep.ParcelRoute

/-! # Occupation moments on a single site and on every normalized box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)

theorem load_site (f : ℕ → ℝ) (x : Site L) :
    P.law.eval (fun q => f (number q.1 x)) =
      P.law.eval (fun q => ∑ y, f (number q.1 y)) / ((L^3:ℕ):ℝ) := by
  let F (a : Site L) : Observable L (L^3) := fun u _ => f (number (occupation u) a)
  have hf (a) : invariant (F a) := by
    intro u τ σ
    simp only [F,occupation_comp]
  have hh (a : Site L) :
      P.law.eval (fun q => f (number q.1 (x+a))) =
      P.law.eval (fun q => f (number q.1 x)) := by
    have he := stationarity P (hf x) (hf (x+a)) a (by
      intro u σ; simp only [F,number_eq_sum,add_left_inj])
    simpa only [F,occupation_place] using he
  rw [P.law.eval_sum univ (fun y q => f (number q.1 y)),← Equiv.sum_comp (Equiv.addLeft x)]
  simp only [Equiv.coe_addLeft,hh,sum_const,card_univ,site_card,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne L)) : ((L^3:ℕ):ℝ) ≠ 0)]

theorem site_one (x : Site L) : P.law.eval (fun q => (number q.1 x:ℝ)) = 1 := by
  rw [load_site P (fun n => (n:ℝ)) x]
  simp only [← Nat.cast_sum,number_sum,Weighted.const_eval _ P.total]
  exact div_self (Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne L)))

theorem site_energy (x : Site L) : P.law.eval (fun q => (number q.1 x:ℝ)^2) ≤ 33 := by
  rw [load_site P (fun n => (n:ℝ)^2) x]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (pow_pos (NeZero.pos L) 3) : (0:ℝ) < ((L^3:ℕ):ℝ))).mpr P.square_load

theorem energy_mean (ha : A.total = 1) :
    P.law.eval (fun q => energy q.1 A) ≤ 33 := by
  unfold energy
  rw [P.law.eval_swap]
  exact A.eval_upper ha fun x _ => site_energy P x

theorem exposure_mean (ha : A.total = 1) (k R : ℕ) :
    P.law.eval (fun q => exposure q R k A) ≤ (((2*R+1)^3:ℕ):ℝ)/k := by
  unfold exposure
  rw [P.law.eval_swap]
  refine A.eval_upper ha fun x _ => ?_
  simp only [crowd,Nat.cast_sum,Weighted.eval_div,P.law.eval_sum _ (fun y q => (number q.1 y:ℝ)),
    site_one,sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (district_bound R x)) (by positivity)

omit [NeZero L] in
theorem stock_zero (q : Tip (Site L) p) (A : Weighted (Site L)) :
    stock q.1 A = q.localMass 0 A := by
  have hh (i : Fin p) : Long 0 q.2 i := card_pos.mpr ⟨i,orbit_self _ _⟩
  rw [← counted,← lights]
  simp only [flag_one (hh _),mul_one]

end Mott.Profile
