module

public import Sweep.RationTest

/-! # Uniform integrability survives projection to the common records -/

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
theorem retain_mul (g : A → ℝ) (f : Ω → ℝ) :
    W.eval (fun z => g z * (P.sectionAt Z G z).eval f) =
    P.eval (fun x => g (Z x) * retained P Z G W x * f x) := by
  rw [rewrite_eval]
  exact P.eval_congr fun x _ => by simp only [retained,mul_ite,ite_mul,mul_zero,zero_mul]

theorem retain_mass (g : A → ℝ) :
    P.eval (fun x => g (Z x) * retained P Z G W x) = W.eval g := by
  have hh := retain_mul (P:=P) (Z:=Z) (G:=G) (W:=W) g (fun _ => 1)
  simp only [mul_one,eval_const,one_mul] at hh
  refine hh.symm.trans (W.eval_congr fun z hz => ?_)
  rw [h.normal hz,mul_one]

theorem lift {δ : ℝ} {f : Ω → ℝ} (hf : P.loses f δ b) :
    W.loses (fun z => (P.sectionAt Z G z).eval f) δ b := by
  intro g hg hc
  let a := fun x => g (Z x) * retained P Z G W x
  have ha (x : Ω) (_ : x ∈ P.dom) : a x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hz : Z x ∈ W.dom
    · exact ⟨mul_nonneg (hg _ hz).1 (h.retained_bounds x).1,
        (mul_le_of_le_one_left (h.retained_bounds x).1 (hg _ hz).2).trans (h.retained_bounds x).2⟩
    simp [a,retained,factor,hz]
  refine le_trans ?_ (hf a ha ((h.retain_mass g).trans_le hc))
  rw [← retain_mul (P:=P) (Z:=Z) (G:=G) (W:=W) g (fun x => |f x|)]
  exact W.eval_mono fun z hz => mul_le_mul_of_nonneg_left (abs_eval _ _) (hg _ hz).1

theorem miss {δ : ℝ} {f : Ω → ℝ} (hf : P.loses f δ b) (hc : P.total - W.total ≤ δ) :
    |P.eval f - W.eval (fun z => (P.sectionAt Z G z).eval f)| ≤ b := by
  rw [kept_eval]
  exact hf.omit_part (fun x _ => h.retained_bounds x) (by rwa [h.kept_total])

end Panel

end Mott.Weighted
