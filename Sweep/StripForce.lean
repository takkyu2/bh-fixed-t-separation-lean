module

public import Sweep.RowEdge
public import Winding.BandLimit

/-! # Summing the costs of the strips without duplicating any contact -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

open Signal
variable [NeZero (3*H)] {garden : Garden H L}
  {g₀ u₀ z₀ : ℕ} {π : Reel p n m} {coin : Toss B.Mark}


theorem Signal.one_strip (D : Signal B) (hc : Climb ℓ g₀ u₀ z₀ L)
    (hx : ℓ.o = fun _ => 2) (hz : ℓ.zoned L) (ho : StripOrder B E α) (hM : 0 < M)
    (he : B.linked E b α D.aligned garden ℓ D.axis D.root D.c) :
    (L:ℝ) ≤ resistance ℓ * D.stripExpense b := by
  let i₀ : Fin (M+1) := ⟨1,by omega⟩
  have hi₀ : i₀ ≠ 0 := by exact fun h => by have := congrArg Fin.val h; simp [i₀] at this
  have hh : Passage.screened ℓ D.axis (D.lineValue E b α i₀ (ℓ.B/16)) (D.allocation b ℓ) := by
    intro j hj
    obtain ⟨w,A,hp⟩ := he j hj
    exact ⟨A,hp.clear,fun _ h => D.row_edge hi₀ ho hz hp h⟩
  have ht := Passage.linear hc hx hh (D.allocation_pos b ℓ)
  exact ht.trans ((mul_le_mul_of_nonneg_left (D.allocation_sum b ℓ) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

theorem strip_marked (hc : Climb ℓ g₀ u₀ z₀ L)
    (hx : ℓ.o = fun _ => 2) (hz : ℓ.zoned L) (ho : StripOrder B E α) (hM : 0 < M)
    (garden : Garden H L) (i : Axis) (a : Fin p) (π : Reel p n m) (coin : Toss B.Mark) :
    (L:ℝ) * (∑ b, flag (B.onStrip E b α garden ℓ i a π coin)) ≤
      resistance ℓ * current B i (rootPort n m a) π coin := by
  by_cases ha : B.Aligned π
  · let D : Signal B := ⟨π,coin,i,a,ha⟩
    change _ ≤ resistance ℓ * D.loss
    rw [← D.exact_sum,mul_sum,mul_sum]
    refine sum_le_sum fun b _ => ?_
    by_cases ht : B.onStrip E b α garden ℓ i a π coin
    · rw [flag_one ht,mul_one]
      obtain ⟨_,he⟩ := ht
      exact D.one_strip hc hx hz ho hM he
    rw [flag_zero ht,mul_zero]
    exact mul_nonneg (resistance_pos _).le (D.stripExpense_pos b)
  have hh (b) : ¬B.onStrip E b α garden ℓ i a π coin := fun he => ha he.choose
  simp only [flag_zero (hh _),sum_const_zero,mul_zero]
  exact mul_nonneg (resistance_pos _).le (markedEnergy_nonneg _ _ _ _)

theorem strip_mean (hc : Climb ℓ g₀ u₀ z₀ L)
    (hx : ℓ.o = fun _ => 2) (hz : ℓ.zoned L) (ho : StripOrder B E α) (hM : 0 < M)
    (garden : Garden H L) (i : Axis) :
    (L:ℝ) * (∑ b, B.stripProb E b α garden ℓ i) ≤
      resistance ℓ * (2 * (spool B.slots B.z).eval (fun π =>
        self (filmD B.slots (seam i) B.z) (dial π))) := by
  rw [← B.align_law]
  simp only [Book.stripProb,Weighted.event_flag,← Weighted.eval_sum]
  rw [← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun π _ => ?_
  rw [← Weighted.eval_mul]
  apply Weighted.eval_upper _ (unif_total _)
  intro a _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (circuit_bound B i (rootPort n m a) (B.straight π))
    (resistance_pos ℓ).le)
  rw [← Weighted.eval_mul,← Weighted.eval_mul]
  exact Weighted.eval_mono _ fun c _ => strip_marked hc hx hz ho hM garden i a _ c

end Mott.Wind

