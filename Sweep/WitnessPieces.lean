module

public import Sweep.WitnessJoin

/-! # A refinement estimate for squared displacements on all fragments -/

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




def pieces (f : Perm α) (q : α → ℝ) (P : Finset α) :=
  ∑ B ∈ fragments f P, flow q B ^ 2

theorem pieces_pos (f : Perm α) (q : α → ℝ) (P : Finset α) : 0 ≤ pieces f q P :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem pieces_eq (f : Perm α) (q : α → ℝ) (P : Finset α) :
    pieces f q P = (∑ x ∈ P, flow q (shard f P x)^2) + ∑ B ∈ dark f P, flow q B^2 := by
  have hh : Disjoint (P.image (shard f P)) (dark f P) := by
    refine disjoint_left.mpr fun B hb h => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact disjoint_left.mp (mem_filter.mp h).2 (shard_self _ hx) hx
  rw [pieces,fragments,sum_union hh,sum_image]
  intro x hx y hy he
  exact (mem_shard.mp (he ▸ shard_self f hx : x ∈ shard f P y)).stop hx |>.symm

omit [NeZero L] in
theorem pieces_join {J : ℝ} (hJ : 1 ≤ J) (hw : wide f s t q) (hP : P ⊆ U)
    (hk : ∀ B ∈ fragments f P, #(B ∩ U) ≤ k) :
    pieces f q P ≤ (1+1/J)*pieces f q U + markLoss J k*farPower f U s t q := by
  let w (x : α) := (1+1/J)*flow q (shard f U x)^2 +
    markLoss J k * (flag (reachableFar f U s t x)*flow q (shard f U x)^2)
  have h₀ : 0 < J := by linarith
  have ha : pieces f q P ≤ ∑ B ∈ fragments f P,
      ((∑ x ∈ B ∩ U, w x) + (1+1/J)*(if Disjoint B U then flow q B ^ 2 else 0)) := by
    refine sum_le_sum fun B hb => ?_
    split
    · rename_i hd
      rw [disjoint_iff_inter_eq_empty.mp hd,sum_empty,zero_add,add_mul,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    rw [mul_zero,add_zero]
    exact wide_join hJ hw hb hP (by assumption) (hk B hb)
  rw [sum_add_distrib,fragment_collect,← mul_sum,← sum_filter] at ha
  have hb : ∑ B ∈ (fragments f P).filter (fun B => Disjoint B U), flow q B ^ 2 ≤
      ∑ B ∈ dark f U, flow q B ^ 2 := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    exact fun B hb => fragment_untouched (mem_filter.mp hb).1 hP (mem_filter.mp hb).2
  refine ha.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_)
  unfold w farPower
  rw [sum_add_distrib,← mul_sum,← mul_sum,pieces_eq,mul_add (1+1/J),add_right_comm]

theorem pieces_rough (f : Perm α) (P : Finset α) (hq : ∀ x, |q x| ≤ 1) :
    pieces f q P ≤ 2*48019^2*(Fintype.card α:ℝ)^5 := by
  let T := Fintype.card α
  have hc : #(fragments f P) ≤ 2*T :=
    (card_union_le _ _).trans (by
      rw [two_mul]
      exact Nat.add_le_add (card_image_le.trans (card_le_univ _))
        ((card_filter_le _ _).trans (card_image_le.trans (card_le_univ _))))
  have he (B : Finset α) : |flow q B| ≤ (T:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => hq x)).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_univ _)
  refine (sum_le_sum (s := fragments f P) fun B _ =>
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (he B) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) (sq_nonneg _)).trans ?_
  push_cast
  change 2 * (T:ℝ) * T^2 ≤ 2*48019^2*(T:ℝ)^5
  by_cases h : T = 0
  · simp [h]
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul (by norm_num) (by exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < T) (show 3 ≤ 5 by decide))) (by positivity) (by norm_num)

end Mott.Wind.Resolvent
