module

public import Sweep.DoubleCell
public import Mott.MissMean

/-! # Counting joint failures in the spatial and temporal hierarchy -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Cylinder
set_option synthInstance.maxSize 512

open BoxGrid
variable {Ω κ : Type} {b c d k n r R H a m : ℕ}
  {x y z X Y Z : Node} {U V W : Finset Node}
  {P : Weighted Ω} {D θ ε : ℝ} {test : Ω → Node → Prop}

def absent (test : Ω → Node → Prop) (U : Finset Node) (ω : Ω) := ∀ X ∈ U, ¬test ω X

def advance (b k : ℕ) (test : Ω → Node → Prop) := fun ω => intact b (test ω) k

structure Scarcity (b n r : ℕ) (P : Weighted Ω) (test : Ω → Node → Prop) (D θ : ℝ) : Prop where
  positive : 0 < b
  scale : 0 ≤ D
  rate : 0 ≤ θ
  base : ∀ V, Scatter b n r V →
    (b^8:ℝ)^V.card * P.event (absent test V) ≤ D * θ^V.card

theorem Scarcity.step (h : Scarcity b n r P test D θ) (hk : k ≤ n)
    (hu : Scatter b (n-k) r U) :
    (b^8:ℝ)^U.card * P.event (absent (advance b k test) U) ≤ D * θ^(2^k*U.card) := by
  induction k generalizing U with
  | zero =>
    have he : advance b 0 test = test := by funext ω X; exact propext intact_zero
    rw [he,pow_zero,one_mul]
    exact h.base _ (by simpa using hu)
  | succ k ih =>
    let e := fun (g : Fork b U) ω => proper g ∧ absent (advance b k test) (branch g) ω
    have he : P.event (absent (advance b (k+1) test) U) ≤ ∑ g, P.event (e g) := by
      refine P.event_union univ e ?_
      intro ω _ hh
      obtain ⟨g,hg,hg'⟩ := all_double (U := U) fun X hX => broken.mp (hh X hX)
      exact ⟨g,mem_univ _,hg,hg'⟩
    let c : ℝ := (b^8:ℝ)^U.card
    let u := D * θ^(2^(k+1)*U.card)
    have hp := h.positive
    have hc : 0 < c := by unfold c; positivity
    have h' (g : Fork b U) : c^2 * P.event (e g) ≤ u := by
      by_cases hg : proper g
      · have hi := ih (U := branch g) (by omega)
          (by rw [show n-k = n-(k+1)+1 by omega]; exact hu.branch g)
        rw [branch_card hg,pow_mul,show 2^k * (U.card*2) = 2^(k+1)*U.card by ring] at hi
        exact le_trans (mul_le_mul_of_nonneg_left
          (P.event_mono (fun _ _ h' => h'.2)) (sq_nonneg _)) hi
      have hz : P.event (e g) = 0 := by
        simp only [e,hg,false_and,Weighted.event_flag,flag_zero (not_false),
          Weighted.eval_const,zero_mul]
      rw [hz,mul_zero]
      exact mul_nonneg h.scale (pow_nonneg h.rate _)
    have hl := sum_le_sum (s := univ) fun g _ => h' g
    rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ,fork_count,Nat.cast_pow,Nat.cast_pow] at hl
    apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left he (mul_nonneg hc.le hc.le)) ?_
    rw [sq] at hl
    exact hl

theorem Scarcity.bound (h : Scarcity b n r P test D θ) (hk : k ≤ n)
    (hu : Scatter b (n-k) r U) :
    P.event (absent (advance b k test) U) ≤ D * θ^(2^k*U.card) := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast h.positive
  exact le_trans (le_mul_of_one_le_left (P.event_nonneg _)
    (one_le_pow₀ (one_le_pow₀ hb))) (h.step hk hu)

theorem Scarcity.one (h : Scarcity b n 1 P test D θ) (hk : k ≤ n) (X : Node) :
    P.event (fun ω => ¬intact b (test ω) k X) ≤ D * θ^(2^k) := by
  have he := h.bound (U := {X}) hk (scatter_card _ _ (by simp))
  unfold absent advance at he
  simpa using he

theorem absent_product (test : Ω → Node → Prop) (V : Finset Node) (ω : Ω) :
    (∏ X ∈ V, flag (¬test ω X)) = flag (absent test V ω) := by
  by_cases h : absent test V ω
  · rw [flag_one h]
    exact prod_eq_one fun X hx => flag_one (h X hx)
  rw [flag_zero h]
  unfold absent at h; push Not at h
  obtain ⟨X,hx,he⟩ := h
  exact prod_eq_zero hx (flag_zero (not_not.mpr he))

theorem absent_exp (test : Ω → Node → Prop) (V : Finset Node) (ω : Ω) :
    Real.exp ((1/2) * ∑ X ∈ V, flag (¬test ω X)) ≤
      ∑ W ∈ V.powerset, flag (absent test W ω) := by
  have hs : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  rw [mul_sum,Real.exp_sum]
  simp_rw [← absent_product]
  rw [← prod_add_one]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun X _ => ?_
  by_cases he : test ω X
  · rw [flag_zero (not_not.mpr he),mul_zero,Real.exp_zero,zero_add]
  rw [flag_one he,mul_one,one_add_one_eq_two]
  exact hs

theorem absent_average (hp : P.total = 1) (ht : 0 ≤ θ)
    (hh : ∀ W ⊆ V, P.event (absent test W) ≤ D*θ^W.card) :
    P.eval (fun ω => ∑ X ∈ V, flag (¬test ω X)) ≤
      2*D + 2*V.card*θ := by
  have h : P.eval (fun ω => Real.exp ((1/2) * ∑ X ∈ V, flag (¬test ω X))) ≤
      Real.exp (D+V.card*θ) * P.total := by
    rw [hp,mul_one,Real.exp_add,Real.exp_nat_mul]
    refine (P.eval_mono (fun ω _ => absent_exp test V ω)).trans ?_
    rw [P.eval_sum]
    refine (sum_le_sum fun W hw => hh W (mem_powerset.mp hw)).trans ?_
    rw [← mul_sum,show (∑ W ∈ V.powerset, θ^W.card) = (θ+1)^V.card by
      simpa only [prod_const] using (prod_add_one (f := fun _ => θ) V).symm]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D))
      (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp θ) _) (by positivity)
      (Real.exp_pos _).le
  have he := P.eval_le_of_exp h
  rw [P.eval_mul,hp,mul_one] at he
  linarith only [he]

theorem advance_average (hp : P.total = 1)
    (h : ∀ r, Scarcity b n r P test D θ) (hk : k ≤ n) (V : Finset Node) :
    P.eval (fun ω => ∑ X ∈ V, flag (¬intact b (test ω) k X)) ≤
      2*D + 2*V.card*θ^(2^k) := by
  refine absent_average (test := advance b k test) hp (pow_nonneg (h 1).rate _) ?_
  intro W _
  rw [← pow_mul]
  exact (h W.card).bound hk (scatter_card _ _ le_rfl)

end Mott.Cylinder
