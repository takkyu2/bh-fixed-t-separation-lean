module

public import Sweep.SliceDom

/-! # Marginal domination and the cost of discarding unmatched observations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}

namespace Panel
variable (h : Panel P Z G W)
include h


omit h in
def retained (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (W : Weighted A) (x : Ω) :=
  if G x then factor P Z G W (Z x) else 0

theorem retained_bounds (x : Ω) : retained P Z G W x ∈ Set.Icc (0:ℝ) 1 := by
  unfold retained
  split
  · exact h.range_factor _
  exact ⟨le_rfl,zero_le_one⟩

omit h in
theorem kept_eval (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (W : Weighted A) (f : Ω → ℝ) :
    W.eval (fun z => (P.sectionAt Z G z).eval f) =
      P.eval (fun x => retained P Z G W x * f x) := by
  simpa only [retained,ite_mul,zero_mul,one_mul] using
    rewrite_eval P Z G W (fun _ => 1) f

theorem kept_total : P.eval (retained P Z G W) = W.total := by
  have he := kept_eval P Z G W (fun _ => 1)
  simp only [eval_const,one_mul,mul_one] at he
  exact he.symm.trans ((W.eval_congr (g:=fun _ => 1) fun z hz => h.normal hz).trans
    (by rw [eval_const,one_mul]))

theorem dominates {f : Ω → ℝ} (hf : ∀ x ∈ P.dom, 0 ≤ f x) :
    W.eval (fun z => (P.sectionAt Z G z).eval f) ≤ P.eval f := by
  rw [kept_eval]
  exact P.eval_mono fun x hx => mul_le_of_le_one_left (hf x hx) (h.retained_bounds x).2

theorem total_le : W.total ≤ P.total := by
  rw [← h.kept_total,← one_mul P.total,← eval_const]
  exact P.eval_mono fun x _ => (h.retained_bounds x).2

theorem gap {f : Ω → ℝ} (g : Ω → ℝ) (hg : ∀ x ∈ P.dom, 0 ≤ g x)
    (hf : ∀ x ∈ P.dom, |f x| ≤ g x + b) :
    |P.eval f - W.eval (fun z => (P.sectionAt Z G z).eval f)| ≤
      P.eval g + b * (P.total - W.total) := by
  rw [kept_eval,← eval_sub,← h.kept_total,← one_mul P.total,← eval_const,
    ← eval_sub,← eval_mul,← eval_add]
  refine (P.abs_eval _).trans (P.eval_mono fun x hx => ?_)
  have h₁ := h.retained_bounds x
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁.2)]
  refine (mul_le_mul_of_nonneg_left (hf x hx) (sub_nonneg.mpr h₁.2)).trans ?_
  rw [mul_add,mul_comm _ b]
  exact add_le_add (mul_le_of_le_one_left (hg x hx) (sub_le_self _ h₁.1)) le_rfl

theorem project_abs (f : Ω → ℝ) :
    W.eval (fun z => |(P.sectionAt Z G z).eval f|) ≤ P.eval (fun x => |f x|) :=
  (W.eval_mono (fun _ _ => abs_eval _ _)).trans (h.dominates fun _ _ => abs_nonneg _)

omit h in
theorem attain (f : Ω → ℝ) : ∃ v : A → ℝ, (∀ z, |v z| ≤ 1) ∧
    W.eval (fun z => |(P.sectionAt Z G z).eval f|) =
    W.eval (fun z => (P.sectionAt Z G z).eval fun x => v (Z x) * f x) := by
  let v := fun z => if 0 ≤ (P.sectionAt Z G z).eval f then (1:ℝ) else -1
  refine ⟨v,fun z => by unfold v; split <;> norm_num,?_⟩
  refine W.eval_congr fun z _ => ?_
  have hh : |(P.sectionAt Z G z).eval f| = v z * (P.sectionAt Z G z).eval f := by
    unfold v
    split
    · simpa only [one_mul] using abs_of_nonneg (by assumption : 0 ≤ (P.sectionAt Z G z).eval f)
    rw [neg_one_mul,abs_of_neg (lt_of_not_ge (by assumption))]
  rw [hh,← eval_mul]
  exact eval_congr _ fun x hx => by rw [(section_mem.mp hx).2.2]

end Panel

end Mott.Weighted
