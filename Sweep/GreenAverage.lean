module

public import Sweep.GreenEnergy

/-! # A calculus of upper bounds for integrable path costs -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} {R v g C D : ℝ}


abbrev Cost (L : ℕ) := ∀ n : ℕ, Word L n → ℝ

def Within (v g : ℝ) (F : Cost L) (C : ℝ) :=
  ∃ m : ℝ, HasSum (fun n => ∑ a : History L n, mass v g a * F n a.2.2) m ∧ m ≤ C

variable {F G : Cost L}

theorem Within.weaken (h : Within v g F C) (he : C ≤ D) : Within v g F D := by
  obtain ⟨m,hm,he'⟩ := h
  exact ⟨m,hm,he'.trans he⟩

theorem Within.dominate (h : Within v g F C) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (hG : ∀ n w, 0 ≤ G n w) (he : ∀ n w, G n w ≤ F n w) : Within v g G C := by
  obtain ⟨m,hm,hu⟩ := h
  have hh (n : ℕ) : (∑ a : History L n, mass v g a * G n a.2.2) ≤
      ∑ a : History L n, mass v g a * F n a.2.2 :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (he _ _) (mass_nonneg hv hg a)
  have ht := Summable.of_nonneg_of_le
    (fun n => sum_nonneg fun a _ => mul_nonneg (mass_nonneg hv hg a) (hG n _)) hh hm.summable
  exact ⟨_,ht.hasSum,(hasSum_le hh ht.hasSum hm).trans hu⟩

theorem Within.add (h : Within v g F C) (k : Within v g G D) :
    Within v g (fun n w => F n w + G n w) (C+D) := by
  obtain ⟨m,hm,hu⟩ := h
  obtain ⟨b,hb,hb'⟩ := k
  refine ⟨m+b,?_,add_le_add hu hb'⟩
  simp only [mul_add,sum_add_distrib]
  exact hm.add hb

theorem Within.scale (h : Within v g F C) {t : ℝ} (ht : 0 ≤ t) :
    Within v g (fun n w => t * F n w) (t*C) := by
  obtain ⟨m,hm,hu⟩ := h
  refine ⟨t*m,?_,mul_le_mul_of_nonneg_left hu ht⟩
  apply (hm.mul_left t).congr_fun
  intro n
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem within_sum {E : Type} (s : Finset E) {f : E → Cost L} {b : E → ℝ}
    (hh : ∀ e, Within v g (f e) (b e)) :
    Within v g (fun n w => ∑ e ∈ s, f e n w) (∑ e ∈ s, b e) := by
  unfold Within at hh
  choose M hm hb using hh
  refine ⟨_,?_,sum_le_sum fun e _ => hb e⟩
  apply (hasSum_sum (s := s) (fun e _ => hm e)).congr_fun
  intro n
  simp only [mul_sum]
  exact sum_comm

end Sweep.Current
