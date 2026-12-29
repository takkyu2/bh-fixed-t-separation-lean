module

public import Sweep.ShardPrice

/-! # Doubling the marking density under the joint switch and pin law -/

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


open Spray TestSet
variable (S : Spray α) (G : TestSet α) {r η : ℝ} {k J n : ℕ}


def billDiag :=
  (blend ι S).eval fun a => G.diagonal (D.run a.1) (marks a.2)

def billCross :=
  (blend ι S).eval fun a => G.crossTotal (D.run a.1) (marks a.2)

def billPower :=
  (blend ι S).eval fun a => G.weigh (arcPower (D.run a.1) (marks a.2)) ^ 2

theorem billDiag_nn : 0 ≤ billDiag D S G :=
  Weighted.eval_nonneg _ fun _ _ => G.diagonal_pos _ _

theorem billCross_nn : 0 ≤ billCross D S G :=
  Weighted.eval_nonneg _ fun _ _ => G.crossTotal_pos _ _

theorem removed_bill : removedFourth D S G ≤ billDiag D S G :=
  Weighted.eval_mono _ fun _ _ => G.dark_le _ _

theorem power_bill : billPower D S G ≤ billDiag D S G + billCross D S G := by
  unfold billDiag billCross
  rw [← Weighted.eval_add]
  exact Weighted.eval_mono _ fun _ _ => G.arc_bound _ _

theorem bill_draw : billDiag D S G =
    (fair ι).law.eval fun c => draw S univ (G.diagonal (D.run c)) := by
  simp only [billDiag,blend,Weighted.paired_eval,draw_full]

theorem bill_top (hg : G.cap) (hr : ∀ x, S.p x = r) (hp : 1/4 ≤ r) (hu : r ≤ 1/2)
    (hJ : 1 ≤ J) (k : ℕ) :
    billDiag D S G ≤ markLoss J k*(Fintype.card α * (48019:ℝ))^2 + thinError α k := by
  rw [bill_draw]
  refine Weighted.eval_upper _ (Coins.total _) fun c _ => ?_
  exact G.thin_top S hg hr hp hu (by exact_mod_cast hJ) _ k

theorem bill_twice (hg : G.cap) (hr : ∀ x, S.p x = r) (hp : 0 < r) (hu : 2*r ≤ 1/2)
    (hJ : 1 ≤ J) (k : ℕ) :
    let H := uniformPins α (by linarith : 0 < 2*r) hu
    billDiag D S G ≤ (1+1/(J:ℝ))*billDiag D H G + markLoss J k*billCross D H G + thinError α k := by
  intro H
  let R := uniformPins α (by norm_num : (0:ℝ) < 1/2) le_rfl
  have he (x : α) : S.p x = H.p x * R.p x := by
    rw [hr]; change r = 2*r * (1/2); ring
  rw [bill_draw]
  unfold billDiag billCross
  rw [← blend_const H ι (thinError α k),← Weighted.eval_mul,← Weighted.eval_mul,
    ← Weighted.eval_add,← Weighted.eval_add,blend,Weighted.paired_eval]
  refine Weighted.eval_mono _ fun c _ => ?_
  rw [draw_two S H R he,draw_full]
  exact Weighted.eval_mono _ fun y _ =>
    G.thin R hg (r := 1/2) (fun _ => rfl) (by norm_num) le_rfl (by exact_mod_cast hJ) _ _ k

end Mott.Wind.Resolvent
