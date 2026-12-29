module

public import Sweep.WideDyadic
public import Sweep.WideMono

/-! # Uniform lower probability on a fixed compact interval of exchange times -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.ScaleChoice
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Schedule
set_option exponentiation.threshold 200000
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}
variable {Y Z m m₁ : ℕ}

open Spec Recorder MeasureTheory

open Sweep.Kernel

theorem Wide.glue {x y z : ℝ} (h : Wide x y) (k : Wide y z) : Wide x z := by
  obtain ⟨R,d,a,p,hR,hd,ha,hp,h⟩ := h
  obtain ⟨S,e,b,q,hS,he,hb,hq,k⟩ := k
  refine ⟨min R S,min d e,min a b,min p q,lt_min hR hS,lt_min hd he,lt_min ha hb,lt_min hp hq,?_⟩
  filter_upwards [h,k] with L hL kL
  intro U β hU hβ ht hR' i
  rcases le_total (2*β/U) y with h'|h'
  · exact (min_le_left _ _).trans ((hL U β hU hβ ⟨ht.1,h'⟩ (le_min_iff.mp hR').1 i).trans
      (chance_mono hβ.le hU.le (min_le_left _ _)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) i L))
  exact (min_le_right _ _).trans ((kL U β hU hβ ⟨h',ht.2⟩ (le_min_iff.mp hR').2 i).trans
    (chance_mono hβ.le hU.le (min_le_right _ _)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) i L))

theorem wide_compact : ∃ S : ℝ, 2048 ≤ S ∧ ∀ B : ℝ, S ≤ B → Wide S B := by
  obtain ⟨S,hS,h⟩ := wide_dyadic
  have hs : 0 < S := by linarith
  have aux : ∀ n : ℕ, Wide S (2^(n+1)*S) := by
    intro n
    induction n with
    | zero => simpa using h S le_rfl
    | succ n ih =>
      rw [pow_succ, mul_comm (2^(n+1):ℝ), mul_assoc]
      exact ih.glue (h _ (le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))))
  refine ⟨S,hS,fun B _ => ?_⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B/S) (by norm_num : (1:ℝ) < 2)
  have hB : B ≤ 2^(n+1)*S := by
    exact (div_le_iff₀ hs).mp (hn.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  obtain ⟨R,d,a,p,hR,hd,ha,hp,he⟩ := aux n
  exact ⟨R,d,a,p,hR,hd,ha,hp,he.mono fun _ hL U β hU hβ hu => hL U β hU hβ ⟨hu.1,hu.2.trans hB⟩⟩

end Mott.Wind.ScaleChoice

