module

public import Sweep.GeoPayoff

/-! # Subcritical independent bonds with sparse exceptional hyperedges -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Finset S}
  {x y : S} {n : ℕ} {C D : Finset (Finset S)}

variable {Ω : Type} [DecidableEq Ω] {X : Ω → Finset S}
  {w : Ω → ℝ} {P R T U B : Finset S} {J K H : Finset Ω}

omit [DecidableEq Ω] in
theorem extend_cost (hw : ∀ z, 0 ≤ w z) (hf : ∀ x, fee X w H x ≤ toll n)
    (hx : x ∈ R) (hu : x ∈ U)
    (ih : ∀ Q, avg coin univ (grove A X w n (P \ U) Q (unseen X U H)) ≤
      Real.exp (drift n*Q.card)) (B : Finset S) :
    avg coin univ (next A X w n P R H (U,B)) ≤
      Real.exp (drift n*(R.card - 1)) * penalty n (U,B) := by
  let c := Real.exp (drift n * (R.card - 1 + (B.card:ℝ)))
  let e := Real.exp (toll n * U.card)
  let f J := grove A X w n (P \ U) (queue X R U B J) (unseen X U H)
  have ht : e * (c * e) = Real.exp (drift n*(R.card - 1)) * penalty n (U,B) := by
    unfold c e penalty
    dsimp only
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1; ring
  rw [← ht]
  change avg coin univ (fun C => e * ∑ J ∈ (touched X U H).powerset,
    (∏ z ∈ J, w z) * f J C) ≤ _
  rw [avg_left,avg_sum _ _ _ (fun J C => (∏ z ∈ J, w z) * f J C)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_any hw hf U) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun J _ => ?_
  rw [avg_left]
  exact (mul_le_mul_of_nonneg_left (ih _) (prod_nonneg fun z _ => hw z)).trans
    (queue_cost hw X hx hu B J n)

omit [Fintype S] [DecidableEq Ω] in
theorem unseen_in (hp : ∀ z ∈ H, X z ⊆ P) (U : Finset S) :
    ∀ z ∈ unseen X U H, X z ⊆ P \ U := by
  intro z hz x hx
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact mem_sdiff.mpr ⟨hp _ hz hx,fun h => he ⟨x,h,hx⟩⟩

theorem explore [AddCommGroup S] (F : Frame A) (hn : initialCost * ratio^(n+1) ≤ 1/8)
    (hw : ∀ z, 0 ≤ w z) (hf : ∀ x, fee X w H x ≤ toll n) (hp : ∀ z ∈ H, X z ⊆ P)
    (R : Finset S) :
    avg coin univ (grove A X w n P R H) ≤ Real.exp (drift n*R.card) := by
  induction P using Finset.strongInductionOn generalizing H R with
  | _ P ih =>
    by_cases he : R ∩ P = ∅
    · rw [show grove A X w n P R H = fun _ => 1 by
        ext C; exact grove_empty _ _ _ _ _ _ he,avg_const]
      exact Real.one_le_exp_iff.mpr (mul_nonneg (drift_pos _).le (Nat.cast_nonneg _))
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨hx,hpx⟩ := mem_inter.mp hx
    have hs (C : Finset (Finset S)) : P \ zone A x n C ⊂ P := by
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hpx)).2 (center _ _ _ _)⟩
    have hstep (C : Finset (Finset S)) :
        avg coin univ (next A X w n P R H (peek A x n C)) ≤
          Real.exp (drift n*(R.card-1)) * penalty n (peek A x n C) := by
      exact extend_cost hw hf hx (center A C x n)
        (ih _ (hs C) (fun y => (fee_mono hw (filter_subset _ _) y).trans (hf y))
          (unseen_in hp _)) _
    refine (restart hw hp n x R A).trans ((avg_le coin_valid (fun C _ => hstep C)).trans ?_)
    rw [avg_left]
    refine (mul_le_mul_of_nonneg_left (one_step F x hn) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1; ring

theorem percolation [AddCommGroup S] (F : Frame A) (hn : initialCost * ratio^(n+1) ≤ 1/8)
    (hw : ∀ z, 0 ≤ w z) (hf : ∀ x, fee X w H x ≤ toll n) (x : S) :
    ∑ K ∈ H.powerset, avg coin univ (prize A X w n univ {x} K) ≤ Real.exp (1/2) := by
  have he := explore F hn hw hf (fun _ _ => subset_univ _) {x}
  unfold grove at he
  rw [avg_sum _ _ _ (prize A X w n univ {x}),card_singleton,Nat.cast_one,mul_one] at he
  exact he.trans (Real.exp_le_exp.mpr (drift_le _))

end Sweep.Geo
