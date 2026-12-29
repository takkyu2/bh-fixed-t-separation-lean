module

public import Sweep.ProjectionMean

/-! # An expected gradient bound on a ball gives a linear path bound in that ball -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω : Type} (P : Weighted Ω) {L j r : ℕ} [NeZero L] {δ : ℝ}
  {u v : Site L} {f : Site L → Ω → ℝ}


def variation (f : Site L → Ω → ℝ) (u v : Site L) :=
  P.eval fun x => |f u x-f v x|

omit [NeZero L] in
theorem variation_swap (f : Site L → Ω → ℝ) (u v : Site L) :
    P.variation f u v = P.variation f v u :=
  P.eval_congr fun _ _ => abs_sub_comm _ _

omit [NeZero L] in
theorem variation_split (f : Site L → Ω → ℝ) (u v w : Site L) :
    P.variation f u w ≤ P.variation f u v + P.variation f v w := by
  rw [variation,variation,variation,← eval_add]
  exact P.eval_mono fun _ _ => abs_sub_le _ _ _

theorem walking (hd : 0 ≤ δ)
    (h : ∀ x y, separation v x ≤ r → separation v y ≤ r → separation x y ≤ 1 →
      P.variation f x y ≤ δ) (hs : separation u v ≤ j) (hr : j ≤ r) :
    P.variation f u v ≤ j*δ := by
  induction j generalizing u with
  | zero =>
    rw [sep_zero_iff.mp (Nat.eq_zero_of_le_zero hs)]
    simp [variation,eval_const]
  | succ j ih =>
    by_cases he : u = v
    · rw [he]
      simp only [variation,sub_self,abs_zero,eval_const,zero_mul]
      positivity
    obtain ⟨e,ha,ht,_⟩ := step_toward he
    have hx : separation u (dst e) ≤ 1 := ha ▸ Scene.short_edge e
    refine (P.variation_split _ _ (dst e) _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
    exact add_le_add (h _ _ ((sep_symm _ _).trans_le (hs.trans hr))
      ((sep_symm _ _).trans_le (by omega)) hx) (ih (u:=dst e) (by omega) (by omega))

theorem walk_ahead (hd : 0 ≤ δ)
    (h : ∀ x i, separation v x ≤ j → P.variation f (ahead x i) x ≤ δ)
    (hs : separation u v ≤ j) : P.variation f u v ≤ j*δ := by
  refine P.walking hd ?_ hs le_rfl
  intro x y hx hy hxy
  by_cases he : x = y
  · rw [he]
    simpa only [variation,sub_self,abs_zero,eval_const,zero_mul] using hd
  obtain ⟨⟨z,i,b⟩,he₁,he₂,_⟩ := step_toward he
  have he' := sep_zero_iff.mp (show separation (dst (z,i,b)) y = 0 by omega)
  cases b <;> simp only [src,dst,Bool.false_eq_true,↓reduceIte] at he₁ he'
  · rw [← he₁,← he']
    exact h _ _ (he'.symm ▸ hy)
  rw [← he₁,← he',variation_swap]
  exact h _ _ (he₁.symm ▸ hx)

end Mott.Weighted
