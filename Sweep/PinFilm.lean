module

public import Sweep.PinBudget
public import Winding.Link

/-! # From the dyadic estimate to a bound on the canonical film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} {r w h : ℝ}


def row (p n m : ℕ) : Finset (Port p n m) := univ.image (sectionAt (0,0))

theorem row_card : (row p n m).card = p := by
  rw [row,card_image_of_injective _ (sectionAt (0,0)).injective,card_univ,Fintype.card_fin]

theorem trans_of {α : Type} [Fintype α] (f : Perm α) (T : Finset α)
    (h : ∀ x, ∃ y ∈ T, f.SameCycle x y) : transversal f T := by
  intro C hc
  obtain ⟨x,rfl⟩ := representative hc
  obtain ⟨y,hy,he⟩ := h x
  exact ⟨y,mem_inter.mpr ⟨mem_loop.mpr he,hy⟩⟩

theorem row_hits (π : Reel p n m) : transversal (dial π) (row p n m) := by
  refine trans_of _ _ fun x => ⟨_,mem_image_of_mem (sectionAt (0,0)) (mem_univ (past π x)),?_⟩
  rw [same_past,past_zero]

variable [NeZero K] (B : Book τ L K n m p d)

def disp (i : Axis) (z : Port p n m) : ℝ :=
  L * filmD B.slots (seam i) B.z z +
    ((B.chart.dest z i).val : ℝ) - (B.chart.site z i).val

theorem self_disp {π : Reel p n m} (hπ : B.chart.Follows π) (i : Axis) :
    self (disp B i) (dial π) = (L:ℝ)^2 * self (filmD B.slots (seam i) B.z) (dial π) := by
  rw [self,self,mul_sum]
  refine sum_congr rfl fun C hc => ?_
  have he := loop_sum hc (fun z => ((B.chart.site z i).val:ℝ))
  unfold Chart.Follows at hπ
  simp only [hπ] at he
  unfold cost disp
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,he,add_sub_cancel_right,mul_pow]

variable [NeZero p] [Fintype τ] [DecidableEq τ]

def filmCost (J : ℕ) (i : Axis) :=
  (spool B.slots B.z).eval fun π =>
    scaled (B.contacts.circuit (B.straight π)) (row p n m) J (disp B i)

theorem film_bound {J : ℕ} (hj : p ≤ 2^J) (i : Axis) :
    (L:ℝ)^2 * (spool B.slots B.z).eval (fun π =>
      self (filmD B.slots (seam i) B.z) (dial π)) ≤ filmCost B J i := by
  rw [← B.align_law,← Weighted.eval_mul,filmCost,← Weighted.positive_eval,
    ← Weighted.positive_eval _ (fun π =>
      scaled (B.contacts.circuit (B.straight π)) (row p n m) J (disp B i))]
  refine Weighted.eval_mono _ fun π hπ => ?_
  have hf := (B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)).follows
  have ha := scaled_bound (B.contacts.circuit (B.straight π)) (B.contacts.built _) (row p n m)
    (fun c => by rw [Contacts.circuit_run]; exact row_hits _) (row_card.trans_le hj) (disp B i)
  refine le_trans (le_of_eq ?_) ha
  rw [← Weighted.eval_mul]
  exact Weighted.eval_congr _ fun c _ => by
    rw [Contacts.circuit_run,self_disp B (B.contacts.change_follows _ hf)]

end Mott.Wind.Resolvent
