module

public import Sweep.Lace

/-! # The probability of a common cycle from antisymmetric tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks


def laceTest (T : Finset α) (z x : α) (f : Perm α) :=
  flag (attached f T z x) - flag (detached f T z)

def Reverses (P : Finset α) (x y : α) (F : Perm α → ℝ) :=
  (∀ f, |F f| ≤ 1) ∧ ∀ ⦃f g : Perm α⦄ ⦃a b : α⦄, FlipAt f g a b →
    Arc f P x a → Arc f P y b → F g = -F f

theorem lace_reverse (ht : T ⊆ P) (hx : x ∈ T) (hz : z ∉ T) :
    Reverses P x z (laceTest T z x) := by
  refine ⟨fun f => ?_,fun f g a b he ha hb => ?_⟩
  · unfold laceTest flag; split <;> split <;> norm_num
  have hn := ne_of_mem_of_not_mem hx hz
  rw [laceTest,laceTest,attach_flip he ha hb ht hx hz,
    attach_flip he.symm (he.arc_fixed ha hb hn) (he.swap.arc_fixed hb ha hn.symm) ht hx hz,
    neg_sub]

theorem attached_sum (hz : z ∉ T) (ht : T.Nonempty) (f : Perm α) :
    ∑ x ∈ T, flag (attached f T z x) = flag (linked f (insert z T)) := by
  by_cases h : linked f (insert z T)
  · let y := (nextPin f (insert z T)).symm z
    have hy : y ∈ insert z T := next_mem f.symm (mem_insert_self z T)
    have he : nextPin f (insert z T) y = z := apply_symm_apply _ _
    have hn : y ≠ z := fun e => (lone_pin f hz).mpr
      ((congrArg (nextPin f (insert z T)) e.symm).trans he) ((linked_insert_live ht).mp h).2
    rw [sum_eq_single_of_mem y ((mem_insert.mp hy).resolve_left hn),flag_one h,
      flag_one (show attached f T z y from ⟨h,he⟩)]
    exact fun x _ hx => flag_zero (fun h' =>
      hx ((nextPin f _).injective (h'.2.trans he.symm)))
  rw [flag_zero h]
  exact sum_eq_zero fun x _ => flag_zero (fun h' => h h'.1)

theorem lace_identity (hz : z ∉ T) (ht : T.Nonempty) (f : Perm α) :
    ∑ x ∈ T, laceTest T z x f =
      (T.card+1:ℝ) * flag (linked f (insert z T)) - T.card * flag (linked f T) := by
  have hs : flag (linked f T) =
      flag (linked f (insert z T)) + flag (detached f T z) := by
    rw [linked_insert_live ht,detached]
    by_cases hl : Live f T z <;> simp [hl,flag]
  unfold laceTest
  rw [sum_sub_distrib,attached_sum hz ht,sum_const,nsmul_eq_mul,hs]
  ring

variable {Ω : Type} (μ : Weighted Ω) (w : Ω → ℝ) (p : Ω → Perm α) {r : ℝ}

def linkMean (T : Finset α) :=
  μ.eval fun c => w c * flag (linked (p c) T)

theorem link_increment (hz : z ∉ T) (ht : T.Nonempty)
    (hw : ∀ x ∈ T, |μ.eval (fun c => w c * laceTest T z x (p c))| ≤ r) :
    |(T.card+1:ℝ) * linkMean μ w p (insert z T) - T.card * linkMean μ w p T| ≤
      T.card * r := by
  calc
    _ = |∑ x ∈ T, μ.eval (fun c => w c * laceTest T z x (p c))| := by
      unfold linkMean
      rw [← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_sub,← Weighted.eval_sum]
      refine congrArg abs (μ.eval_congr fun c _ => ?_)
      rw [← mul_sum,lace_identity hz ht]
      ring
    _ ≤ ∑ x ∈ T, r := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hw)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem link_decouple (h : T ⊆ P) (ht : T.Nonempty) (hr : 0 ≤ r)
    (hw : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ F, Reverses P x y F →
       |μ.eval (fun c => w c * F (p c))| ≤ r) :
    |linkMean μ w p T - μ.eval w / T.card| ≤ T.card * r := by
  induction T using Finset.induction_on with
  | empty => simp at ht
  | @insert z T hz ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp h
    by_cases hn : T.Nonempty
    · have hi := ih h₂ hn (fun x hx y hy =>
        hw x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      have hh := link_increment μ w p hz hn fun x hx =>
        hw x (mem_insert_of_mem hx) z (mem_insert_self _ _) (ne_of_mem_of_not_mem hx hz)
          _ (lace_reverse h₂ hx hz)
      have hc : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hn
      rw [card_insert_of_notMem hz,Nat.cast_succ]
      apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ)+1 by positivity)
      rw [← abs_of_pos (show 0 < (T.card:ℝ)+1 by positivity),← abs_mul,
        abs_of_pos (show 0 < (T.card:ℝ)+1 by positivity)]
      have he :
          ((T.card:ℝ)+1)*(linkMean μ w p (insert z T) - μ.eval w / (T.card+1:ℝ)) =
          ((T.card:ℝ)+1)*linkMean μ w p (insert z T) - T.card*linkMean μ w p T +
           T.card*(linkMean μ w p T - μ.eval w / T.card) := by
        field_simp
        ring
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add hh (show |(T.card:ℝ)*(_ - _)| ≤
        T.card * (T.card * r) from ?_)).trans ?_)
      · rw [abs_mul,abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left hi hc.le
      nlinarith only [hr,mul_nonneg hc.le hr]
    have he := not_nonempty_iff_eq_empty.mp hn
    subst T
    have hx (f : Perm α) : linked f {z} := by simp [linked]; exact .rfl
    simp [linkMean,flag_one (hx _),hr]

end Mott.Wind.Resolvent
