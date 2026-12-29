module

public import Sweep.DrainCenter

/-! # Dual energy bound at fixed pins without a range requirement on the last edge -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}


omit [Fintype ι] in
theorem drain_dual (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hi : Isolated D B C c) (hu : Flat D B c u)
    {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q)
    (v : C → ℂ) (e : Bool) (hv : ∀ x : C, q x = sectionR e (v x)) :
    (∑ z ∈ B, drain q C z * u (D.run c z))^2 ≤
      10 * (Q:ℝ)^3 * Sweep.Chain.budget (place s C) v * (2 * diff (D.run c) B P u) := by
  let w := fun z => u (D.run c z)
  let t := datum C fun z => w z - averageOn w C
  have hm : ∑ z, t z = 0 := (datum_sum _ _).trans (average_zero _ _)
  have hk := live_markov D hb (mesh_invariant hi.2.1)
  have he : (∑ x, datum C q x * t x)^2 ≤ ‖∑ x, v x * t x‖^2 := by
    rw [Sweep.Current.norm_square]
    simp only [datum,hv,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add]
    cases e <;> simp only [sectionR,Bool.false_eq_true,↓reduceIte] <;>
      first | exact le_add_of_nonneg_left (sq_nonneg _) | exact le_add_of_nonneg_right (sq_nonneg _)
  rw [drain_pair hi.1 q w]
  have ht := budget_pos (place s C) v
  refine (he.trans (hg.dual hk v hm)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (outgoing_power D hb hi hu (averageOn w C)).trans_le
    (pin_dirichlet (hc ▸ marked _ _) hi.1 _ _)

theorem drain_charge (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hi : Isolated D B C c) {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q)
    (v : C → ℂ) (e : Bool) (hv : ∀ x : C, q x = sectionR e (v x)) :
    diff (D.run c) B P (field D B P (drain q C)) ≤
      80 * (Q:ℝ)^3 * Sweep.Chain.budget (place s C) v := by
  have ht := drain_dual D hb hc hi (flat_field D hb hc (drain q C)) hg v e hv
  have hn := budget_pos (place s C) v
  rw [dissipation D hb hc] at ht ⊢
  by_contra! h
  have hh := lt_of_le_of_lt (by positivity : 0 ≤ 80 * (Q:ℝ)^3 * Sweep.Chain.budget (place s C) v) h
  linarith only [ht,mul_lt_mul_of_pos_right h hh]

theorem drain_energy (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hi : Isolated D B C c) {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q)
    (v : C → ℂ) (e : Bool) (hv : ∀ x : C, q x = sectionR e (v x)) :
    energy D B P (drain q C) ≤
      162 * (Q:ℝ)^3 * Sweep.Chain.budget (place s C) v := by
  let u := field D B P (drain q C)
  have hd := drain_charge D hb hc hi hg v e hv
  have he : (∑ z ∈ C, q z ^ 2) ≤ Sweep.Chain.budget (place s C) v := by
    rw [Sweep.Chain.budget,← sum_attach C (fun z => q z^2),attach_eq_univ]
    refine le_trans (sum_le_sum fun z _ => ?_) (le_add_of_nonneg_right
      (Sweep.Current.norm_nonnegative _))
    rw [hv z,Sweep.Current.norm_square]
    cases e <;> simp only [sectionR,Bool.false_eq_true,↓reduceIte] <;>
      first | exact le_add_of_nonneg_left (sq_nonneg _) | exact le_add_of_nonneg_right (sq_nonneg _)
  have hh := (drain_square hi.1 q).trans (he.trans (le_mul_of_one_le_left
    (budget_pos _ _) (one_le_pow₀ (show (1:ℝ) ≤ Q by exact_mod_cast hg.1) (n := 3))))
  rw [corrected D hb hc]
  apply (add_le_add (sum_double B (drain q C) (grad (D.run c) P u)) le_rfl).trans
  unfold diff at hd
  dsimp only [u]
  linarith only [hd,hh,sum_nonneg (s := P) (fun z _ => sq_nonneg (field D B P (drain q C) z))]

end Mott.Wind.Resolvent
