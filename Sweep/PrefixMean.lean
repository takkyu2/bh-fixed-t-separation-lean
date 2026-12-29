module

public import Sweep.PrefixSample

/-! # Sharp short-window gain in the integrated cost of contact signals -/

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

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}

variable {γ E : ℝ}

variable {p : PairSettings} (H T₀ : Spray α)


theorem lead_total (hr : ∀ x, S.p x = 1/(2*n)) (hn : 0 < n)
    (f : Perm α) (q : α → ℝ) :
    ∑ x, leadBill f q n x ≤ 8*(n:ℝ)^2*S.law.eval (fun u => arcPower f (marks u) q) := by
  have hp : 0 < 1/(2*(n:ℝ)) := by positivity
  have hu : 1/(2*(n:ℝ)) ≤ 1 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : (n:ℝ)*(1/(2*n)) ≤ 1/2 := le_of_eq (by field_simp)
  have hh := sum_le_sum (s := univ) fun x _ => sampled_lower S hr hp hu he f q x
  rw [← mul_sum,← Weighted.eval_sum] at hh
  have ht := hh.trans (S.law.eval_mono fun u _ => sampled_le f q n (marks u))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 8*n^2))
  rw [← mul_assoc,show (8:ℝ)*n^2*((1/(2*n))^2/2) = 1 by field_simp; norm_num,one_mul]

omit [Fintype ι] in
theorem signal_average (hb : D.Built) (hr : ∀ x, S.p x = r) (c : Toss ι) (q : α → ℝ)
    (n : ℕ) :
    S.law.eval (fun u => signalTotal D (marks u) q n c) ≤
      2*r^2*n * ∑ x, leadBill (D.run c) q n x := by
  let w := looseBill D (D.run c) q n
  refine (S.law.eval_mono ?_).trans
    ((pair_spray_sum S hr (fun x y => w x y + w y x) (fun _ _ =>
      add_nonneg (looseBill_pos D _ _ _ _ _) (looseBill_pos D _ _ _ _ _))).trans ?_)
  · intro u _
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    rw [two_bills D hb]
    exact add_le_add (first_le D hx (mem_of_mem_erase hy) _ _ _)
      (first_le D (mem_of_mem_erase hy) hx _ _ _)
  have he := sum_le_sum (s := univ) fun x _ => loose_sum D (D.run c) q n x
  rw [← mul_sum] at he
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => w y x)]
  unfold w
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r)]

theorem signal_mean (hb : D.Built) (hr : ∀ x, S.p x = r)
    (ht : ∀ x, H.p x = 1/(2*n)) (hn : 0 < n) (q : α → ℝ) :
    signalMean D S n q ≤ 16*r^2*(n:ℝ)^3 * probesMean D H q := by
  unfold signalMean probesMean
  rw [blend,blend,Weighted.paired_eval,Weighted.paired_eval,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun c _ => (signal_average D S hb hr c q n).trans ?_
  exact (mul_le_mul_of_nonneg_left (lead_total H ht hn (D.run c) q) (by positivity)).trans_eq
    (by ring)

end Mott.Wind.Resolvent
