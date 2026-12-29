module

public import Sweep.MarkScan

/-! # Parseval control of the short wavelengths on every subset -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)

omit [Fintype α] in
theorem partial_le (R : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) (B : Finset α) :
    partialMass R s q₃ B ≤ chargeMass s q₃ B := by
  simp only [partialMass,tested,scan,modeR_sq,chargeMass,vectorCost,currents,normCost,datum,
    Sweep.Current.neg,div_eq_inv_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
      mul_nonneg (green_pos _).le (sq_nonneg _)) (by positivity)

omit [NeZero L] in
theorem count_site (s : α → Site L) (z : Site L) : countAt s z = #{x | s x = z} := by
  unfold countAt
  exact congrArg Finset.card (by ext; simp)

omit [NeZero L] in
theorem crowded_place (hs : Crowded s Q) (B : Finset α) : Crowded (place s B) Q := by
  intro z
  refine le_trans ?_ (hs z)
  rw [count_site,count_site]
  exact card_le_card_of_injOn (fun x : B => x.val)
    (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
    Subtype.val_injective.injOn

omit [NeZero L] in
theorem collected_bound (hs : Crowded s Q) (hq : ∀ z, |q z| ≤ 1) (z : Site L) :
    ‖collect s (fun x => q x) z‖ ≤ Q := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro x _
    simpa using hq x
  simpa only [nsmul_eq_mul,mul_one,count_site] using (Nat.cast_le (α := ℝ)).mpr (hs z)

theorem high_bound (R : ℝ) (hs : Crowded s Q) (hq : ∀ z, |q z| ≤ 1) :
    normCost s q ≤
      ((L^3:ℕ):ℝ)⁻¹ * (∑ k ∈ low L R, Sweep.Current.green k *
        ‖Sweep.Current.spectrum (collect s (fun x => q x)) k‖ ^ 2) +
      R^2 * (Q:ℝ)^2 * (L:ℝ)^3 := by
  let F := collect s (fun x => (q x:ℂ))
  let v := fun k => ‖Sweep.Current.spectrum F k‖ ^ 2
  have hh : ∑ k ∈ (low L R)ᶜ, Sweep.Current.green k * v k ≤ R^2 * ∑ k, v k := by
    rw [mul_sum]
    refine (sum_le_sum (s := (low L R)ᶜ) (g := fun k => R^2*v k) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact fun k hk => mul_le_mul_of_nonneg_right
      (le_of_not_ge fun h => (mem_compl.mp hk) ((in_low k R).mpr h)) (sq_nonneg _)
  rw [normCost,Sweep.Current.neg,← sum_add_sum_compl (low L R),add_div,div_eq_inv_mul]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right hh (by positivity)).trans ?_)
  unfold v
  rw [mul_div_assoc,← Sweep.Current.parseval]
  have he := sum_le_card_nsmul univ (fun x => ‖F x‖ ^ 2) ((Q:ℝ)^2) (fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (collected_bound hs hq x) 2)
  rw [card_univ,site_card,nsmul_eq_mul,Nat.cast_pow] at he
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg R)).trans_eq (by ring)

theorem high_vector (R : ℝ) (hs : Crowded s Q) (hq : ∀ i z, |q₃ i z| ≤ 1) (B : Finset α) :
    chargeMass s q₃ B ≤ partialMass R s q₃ B + 3*R^2 * (Q:ℝ)^2 * (L:ℝ)^3 := by
  have h := sum_le_sum (s := univ) fun i _ => high_bound R (crowded_place hs B)
    (q := datum B (q₃ i)) (fun x => hq i x)
  rw [sum_add_distrib,sum_const,card_univ,show Fintype.card Axis = 3 from Fintype.card_fin 3,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  simp only [partialMass,tested,scan,modeR_sq,chargeMass,vectorCost,currents]
  exact h.trans_eq (by unfold datum; ring)

end Mott.Wind.Resolvent
