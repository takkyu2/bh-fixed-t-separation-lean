module

public import Sweep.LaceBill
public import Sweep.LaceGross

/-! # Separating losses measurable on the fine marks from those on the retained marks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks

variable {q l : α → ℝ} {d n : ℕ} {δ e : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {c : Toss ι} {Λ : ℝ}
variable {u : Fin d → P} {F : Perm α → ℝ}

variable {p : PairSettings} {L Q m : ℕ}
open Sweep.Chain


def coarseCost (p : PairSettings) (m : ℕ) (δ : ℝ) (P : Finset α) (q : α → ℝ) (c : Toss ι) :=
  let f := D.run c
  let Z := arcPower f P q
  6*p.b*(p.error α m + p.e + 4*p.b*p.n*δ)*Z + 12*p.b*p.γ*Z^2 +
    4*p.b*p.e⁻¹*earlyTotal f P p.n q + 6*p.b^2*p.e⁻¹*strengthCap α p.n p.Λ*signalTotal D P q p.n c +
    6*p.b*p.γ⁻¹*flag (collision f P p.n) + (Fintype.card α:ℝ)^4 * flag (p.b < (#P:ℝ))

def fineCost (p : PairSettings) (s : α → Site L) (Q m : ℕ) (U : Finset α) (c : Toss ι) :=
  6*p.b*p.γ⁻¹*pairLoss α p.n p.Λ ^ 2 * flag (¬roundSafe D s Q m p.k p.R p.δ c U)

theorem split_cost (hp : p.Fits L Q) (s : α → Site L) (m : ℕ) (δ : ℝ) (P U : Finset α)
    (q : α → ℝ) (c : Toss ι) :
    let f := D.run c
    bill α p p.b (stutter D p s Q m U c + (4*p.b*p.n*δ+flag (collision f P p.n)))
      (arcPower f P q) (earlyTotal f P p.n q) (signalTotal D P q p.n c) ≤
      coarseCost D p m δ P q c + fineCost D p s Q m U c := by
  intro f
  have hj := indicator_young hp.loss (¬roundSafe D s Q m p.k p.R p.δ c U)
    (arcPower f P q) (pairLoss α p.n p.Λ)
  have hk := indicator_young hp.loss (collision f P p.n) (arcPower f P q) 1
  have hh : 0 ≤ (Fintype.card α:ℝ)^4 * flag (p.b < (#P:ℝ)) :=
    mul_nonneg (by positivity) (flag_nonneg _)
  unfold coarseCost fineCost bill stutter
  dsimp only [f] at hj hk ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hj hp.coarse,mul_le_mul_of_nonneg_left hk hp.coarse]

theorem gross_cost (hp : p.Fits L Q) (hd : 0 ≤ δ)
    (s : α → Site L) (m : ℕ) (P U : Finset α) (q : α → ℝ) (c : Toss ι) :
    (Fintype.card α:ℝ)^4 * flag (p.b < (#P:ℝ)) ≤
      coarseCost D p m δ P q c + fineCost D p s Q m U c := by
  have hr := hp.ratio
  have hg := hp.loss
  have he := hp.error_nn α m
  have hb := hp.coarse
  have ht := hp.floor
  have hh := earlyTotal_pos (D.run c) P p.n q
  have hs := signalTotal_pos D P q p.n c
  have hz : 0 ≤ arcPower (D.run c) P q := sum_nonneg fun _ _ => sq_nonneg _
  unfold coarseCost fineCost
  dsimp only
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_left ?_) (mul_nonneg (by positivity)
    (flag_nonneg _))
  have := flag_nonneg (collision (D.run c) P p.n)
  unfold strengthCap
  positivity

def factor (d : ℕ) := (d+2:ℝ)*scale d

theorem factor_ge (d : ℕ) : 1 ≤ factor d :=
  one_le_mul_of_one_le_of_one_le (one_le_two.trans (le_add_of_nonneg_left
    (Nat.cast_nonneg _))) (scale_ge d)

theorem packet_step (hD : D.Built) (hp : p.Fits L Q) (h : P ⊆ U)
    (hc : p.b*(2*p.n*δ) ≤ 1) (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ δ)
    (hd : 0 ≤ δ) (hm : flow l univ ≤ 1) (hq : ∀ i, |q i| ≤ 1) (s : α → Site L)
    (m d : ℕ) :
    |(fair ι).law.eval (fun c => packets (D.run c) P l q d - independent (D.run c) P l q d)| ≤
     factor d * (fair ι).law.eval (fun c => coarseCost D p m δ P q c + fineCost D p s Q m U c) := by
  by_cases hP : (P.card:ℝ) ≤ p.b
  swap
  · rw [← Weighted.eval_mul]
    refine ((fair ι).law.abs_eval _).trans (Weighted.eval_mono _ fun c _ => ?_)
    have hh := gross_cost D hp hd s m P U q c
    rw [flag_one (lt_of_not_ge hP),mul_one] at hh
    exact (gap_gross _ hq hl hm P d).trans
      (hh.trans (le_mul_of_one_le_left ((by positivity : (0:ℝ) ≤ (Fintype.card α:ℝ)^4).trans hh)
        (factor_ge d)))
  simp only [Weighted.eval_sub,packets,independent,Weighted.eval_sum,div_eq_mul_inv,
    mul_comm _ (Inv.inv _),Weighted.eval_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun u _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun a ha => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => show
      _ ≤ (d+2:ℝ) * (fair ι).law.eval
      (fun c => due D p δ l q (stutter D p s Q m U c) u a b c) from ?_))))).trans ?_)
  · simpa only [div_eq_mul_inv,mul_comm _ (Inv.inv _)] using
      score_mean D hD hp h ha hb hl hd hl' u q s m
  simp only [← mul_sum,← Weighted.eval_sum,factor,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Weighted.eval_mul]
  exact Weighted.eval_mono _ fun c _ =>
    (due_bound D hp hP hc hl hl' hd hm (stutter_nn D hp s m U c) q d c).trans
      (mul_le_mul_of_nonneg_left (split_cost D hp s m δ P U q c) (zero_le_one.trans (scale_ge d)))

end Mott.Wind.Resolvent.Lace
