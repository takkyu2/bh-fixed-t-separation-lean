module

public import Sweep.PDRead

/-! # Independent rows of uniform labels and powers of cycle sizes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

open PD3 PD3.Ewens
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
  {p r k : ℕ} {f : Wiring p} {e : Fin r ≃ PD3.Draw d} {Y : PD3.Draw d → Fin p}


theorem eval_rows (d : I → ℕ) (G : ∀ i, (Fin (d i) → Fin p) → ℝ) :
    (unif (PD3.Draw d → Fin p)).eval (fun Y => ∏ i, G i (fun a => Y ⟨i,a⟩)) =
      ∏ i, (unif (Fin (d i) → Fin p)).eval (G i) := by
  simp only [unif_eval,Fintype.card_fun,Fintype.card_fin,PD3.Draw,Fintype.card_sigma,
    Nat.cast_pow,prod_div_distrib,prod_pow_eq_pow_sum]
  rw [Fintype.prod_sum (κ := fun i => Fin (d i) → Fin p) G]
  congr 1
  exact Fintype.sum_equiv (Equiv.piCurry (fun (i : I) (_ : Fin (d i)) => Fin p)) _ _
    (fun _ => rfl)

theorem eval_aligned (d : I → ℕ) (f : Wiring p) :
    (unif (PD3.Draw d → Fin p)).eval (fun Y => flag (aligned d f Y)) =
      ∏ i, (unif (Fin (d i) → Fin p)).eval (fun x => flag (∀ a b, f.SameCycle (x a) (x b))) := by
  rw [← eval_rows d (fun i x => flag (∀ a b, f.SameCycle (x a) (x b)))]
  apply Weighted.eval_congr
  intro Y _
  by_cases h : aligned d f Y
  · rw [flag_one h,prod_eq_one fun i _ => flag_one (h i)]
  rw [flag_zero h]
  unfold aligned at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ i) (flag_zero hi)).symm

def classes (f : Wiring p) := univ.image (orbit f)

theorem same_flag (f : Wiring p) (hk : 0 < k) (x : Fin k → Fin p) :
    flag (∀ a b, f.SameCycle (x a) (x b)) =
      ∑ C ∈ classes f, ∏ a, flag (x a ∈ C) := by
  let i : Fin k := ⟨0,hk⟩
  have hu : orbit f (x i) ∈ classes f := mem_image_of_mem _ (mem_univ _)
  rw [sum_eq_single_of_mem _ hu]
  · by_cases h : ∀ a b, f.SameCycle (x a) (x b)
    · rw [flag_one h,prod_eq_one fun a _ => flag_one (mem_orbit.mpr (h i a))]
    rw [flag_zero h]
    obtain ⟨j,hj⟩ : ∃ j, ¬ f.SameCycle (x i) (x j) := by
      by_contra! hs
      exact h fun a b => (hs a).symm.trans (hs b)
    exact (prod_eq_zero (mem_univ j) (flag_zero (mt mem_orbit.mp hj))).symm
  rintro C hc he
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc
  exact prod_eq_zero (mem_univ i) (flag_zero fun h => he (orbit_eq (mem_orbit.mp h)))

theorem eval_row (f : Wiring p) (hk : 0 < k) :
    (unif (Fin k → Fin p)).eval (fun x => flag (∀ a b, f.SameCycle (x a) (x b))) =
      ∑ C ∈ classes f, ((C.card:ℝ)/p)^k := by
  simp only [unif_eval,same_flag f hk,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun C _ => ?_
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin p) (fun _ a => flag (a ∈ C))]
  simp only [Atlas.flag_count,filter_mem_eq_inter,univ_inter,prod_const,card_univ,
    Fintype.card_fin,div_pow]

theorem row_mass [NeZero p] (f : Wiring p) : (∑ C ∈ classes f, (C.card:ℝ)/p) = 1 := by
  have he (x : Fin 1 → Fin p) : flag (∀ a b, f.SameCycle (x a) (x b)) = 1 :=
    flag_one fun a b => by rw [Subsingleton.elim a b]
  simpa only [he,Weighted.const_eval _ (unif_total _),pow_one] using
    (eval_row f (k := 1) (by decide)).symm

end Mott.Marks
