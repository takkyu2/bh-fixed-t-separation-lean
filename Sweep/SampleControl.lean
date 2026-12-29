module

public import Sweep.SampleNear
public import Sweep.ContactBudget

/-! # Scaling the two-arc contact estimate to a uniform bound for random samples -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


variable {Ω : Type} {u : Ω → Wiring p} {Y : Weighted Ω} {B : ℝ}
open Profile Tip


def Controlled (Y : Weighted Ω) (u : Ω → Wiring p) (n : ℕ) (B : ℝ) :=
  ∀ {P : Finset (Fin p)} {x y : Fin p} {N G : Wiring p → ℝ}, Test P x y N G →
    |Y.eval (fun z => geometric P x y n G (u z))| ≤ B

def mixed (X : Fin r → Fin p) (i j : Fin r) (n : ℕ) (G : (Fin r → Fin p) → Wiring p → ℝ)
    (f : Wiring p) := payment X i j n (G X) f

theorem Controlled.mixed [NeZero p] (hc : Controlled Y u n B) (hb : 0 ≤ B)
    (G N : (Fin r → Fin p) → Wiring p → ℝ)
    (ht : ∀ X, Function.Injective X → Test (roots X) (X i) (X j) (N X) (G X)) :
    |Y.eval (fun z => (unif (Fin r → Fin p)).eval (fun X =>
      Marks.mixed X i j n G (u z)))| ≤ ((p:ℝ)/n)^2 * B := by
  rw [Y.eval_swap]
  refine (unif _).abs_upper (unif_total _) fun X _ => ?_
  by_cases hx : Function.Injective X
  · have he (z) : Marks.mixed X i j n G (u z) =
        ((p:ℝ)/n)^2 * geometric (roots X) (X i) (X j) n (G X) (u z) := by
      rw [Marks.mixed,payment,flag_one hx,one_mul,weight,ratio,ratio,geometric,portion,portion]
      by_cases hn : n = 0
      · simp [hn]
      have hp := NeZero.pos p
      field_simp
    simp only [he,Y.eval_mul,abs_mul,abs_of_nonneg (sq_nonneg ((p:ℝ)/n))]
    exact mul_le_mul_of_nonneg_left (hc (ht X hx)) (sq_nonneg _)
  simp only [Marks.mixed,payment,flag_zero hx,zero_mul,Y.eval_const,abs_zero]
  positivity

def score (k : ℕ) (τ : Wiring r) (f : Wiring p) :=
  (unif (Fin r → Fin p)).eval fun X => outcome X k τ f

def second (k : ℕ) (f : Wiring p) := (Marked.mass k f)^2

def moveError (r k n p : ℕ) (B : ℝ) :=
  2*(((p:ℝ)/n)^2 * B) + 2*((k:ℝ)/n) + 5*((r:ℝ)^2 * (((n:ℝ)+1)/p))

variable [NeZero p]

theorem compare_mean (hn : 0 < n) (hk : k ≤ n) (hij : i ≠ j) (τ : Wiring r) (f : Wiring p) :
    let U := unif (Fin r → Fin p)
    |score k (τ * swap i j) f - score k τ f -
      U.eval (fun X => mixed X i j n (fun X => exchangeScore X i j k τ) f)| ≤
      second k f - 2*gramMass f -
        U.eval (fun X => mixed X i j n (fun X => splitScore (X i) (X j)) f) +
        2*((k:ℝ)/n) + 5*((r:ℝ)^2 * (((n:ℝ)+1)/p)) := by
  let U := unif (Fin r → Fin p)
  have hh := U.eval_close le_rfl fun X _ => compare hn hk hij X τ f
  rw [U.eval_add,U.eval_mul,U.eval_add,U.const_eval (unif_total _),U.eval_sub,mean_bias hij,
    show U.eval (fun X => difference X i j k τ f) = score k (τ * swap i j) f - score k τ f
      from U.eval_sub _ _] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (apart_error f n r)
    (by norm_num)))

end Mott.Marks
