module

public import Sweep.ParcelWorld

/-! # From a nearly full tiling to the uniform particle fraction -/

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
variable {X Y Z : Point} {d c s : ℕ}
open scoped Fin.NatCast


def portion (I : Finset (Fin p)) := (I.card:ℝ) / p

def intensity (u : Occ (Site L) p) (A : Weighted (Site L)) (I : Finset (Fin p)) :=
  ∑ i ∈ I, light u A i

omit [NeZero L] in
theorem portion_unit (I : Finset (Fin p)) : portion I ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold portion; positivity
  by_cases hp : p = 0
  · simp [portion,hp]
  rw [portion,div_le_iff₀ (by positivity : (0:ℝ) < p),one_mul]
  exact Nat.cast_le.mpr (by simpa using I.card_le_univ)

omit [NeZero L] in
theorem portion_compl [NeZero p] (I : Finset (Fin p)) : portion I + portion Iᶜ = 1 := by
  have hp := NeZero.pos p
  rw [portion,portion,← add_div,← Nat.cast_add,card_add_card_compl,Fintype.card_fin,
    div_self (by positivity)]

omit [NeZero L] in
theorem intensity_compl (u : Occ (Site L) p) (A : Weighted (Site L)) (I : Finset (Fin p)) :
    intensity u A I + intensity u A Iᶜ = stock u A := by
  rw [intensity,intensity,sum_add_sum_compl,lights]

omit [NeZero L] in
theorem intensity_pos (u : Occ (Site L) p) (A : Weighted (Site L)) (I : Finset (Fin p)) :
    0 ≤ intensity u A I := sum_nonneg fun _ _ => positive _ _ _

omit [NeZero L] in
theorem intensity_bound [NeZero p] (hs : sparse A η) (u : Occ (Site L) p) (I : Finset (Fin p)) :
    intensity u A I ≤ ((p:ℝ)*η) * portion I := by
  have hp := NeZero.pos p
  refine (sum_le_sum (s := I) (fun i _ => hs (place u i))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,portion]
  field_simp

theorem mean_stock (ha : A.total = 1) :
    P.law.eval (fun q => stock q.1 A) = 1 := by
  unfold stock
  rw [P.law.eval_swap]
  simp only [site_one,Weighted.const_eval _ ha]

omit [NeZero L] in
theorem deficit [NeZero p] (hs : sparse A η) {v : ℝ} (hv : p*η ≤ 1+v)
    (hu : 0 ≤ v) (ht : v ≤ 7) (u : Occ (Site L) p) (I : Finset (Fin p)) :
    (intensity u A I - portion I)^2 ≤ 8*(1+v-stock u A) + 7*v := by
  have he (J : Finset (Fin p)) : intensity u A J ≤ (1+v)*portion J :=
    (intensity_bound hs u J).trans (mul_le_mul_of_nonneg_right hv (portion_unit J).1)
  have hb : intensity u A I ≤ portion I + v := by
    linarith only [he I,mul_le_of_le_one_right hu (portion_unit I).2]
  have hc : portion I - intensity u A I ≤ 1+v-stock u A := by
    linarith only [he Iᶜ,portion_compl I,intensity_compl u A I,mul_le_of_le_one_right hu
      (portion_unit Iᶜ).2]
  have hd : 0 ≤ 1+v-stock u A := by
    linarith only [he I,he Iᶜ,intensity_compl u A I,congrArg ((1+v)*·) (portion_compl I)]
  rcases le_total (portion I) (intensity u A I) with h|h
  · nlinarith only [hd,hb,h,ht,hu]
  have hw : portion I - intensity u A I ≤ 8 := by
    linarith only [(portion_unit I).2,intensity_pos u A I]
  rw [sub_sq_comm,sq]
  exact (mul_le_mul hw hc (sub_nonneg.mpr h) (by norm_num)).trans (le_add_of_nonneg_right (by positivity))

end Mott.Profile
