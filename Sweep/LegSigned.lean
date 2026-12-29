module

public import Sweep.LegBias

/-! # Finite-volume comparison for signed two-leg measurements -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


variable {S : Type} [Fintype S] {A : S → S → ℝ} {Y : Weighted (Tip S p)} {B : ℝ}
open Tip Profile

def LegControl (Y : Weighted (Tip S p)) (A : S → S → ℝ) (n : ℕ) (B : ℝ) :=
  ∀ {P : Finset (Fin p)} {x y : Fin p} {N G : Wiring p → ℝ}, Test P x y N G →
    |Y.eval (fun q => sensor A x y q * geometric P x y n G q.2)| ≤ B

theorem LegControl.payment_bound [NeZero p] (hc : LegControl Y A n B) (hb : 0 ≤ B) :
    |Y.eval (signedPay A n)| ≤ ((p:ℝ)/n)^2 * B := by
  unfold signedPay
  rw [Y.eval_swap]
  refine (unif _).abs_upper (unif_total _) fun X _ => ?_
  by_cases hx : Function.Injective X
  · have hh := hc (split_test (root_mem X 0) (root_mem X 1) (hx.ne (by decide)))
    have he (q : Tip S p) : sensor A (X 0) (X 1) q *
        payment X 0 1 n (splitScore (X 0) (X 1)) q.2 =
        ((p:ℝ)/n)^2 * (sensor A (X 0) (X 1) q *
          geometric (roots X) (X 0) (X 1) n (splitScore (X 0) (X 1)) q.2) := by
      rw [payment,flag_one hx,one_mul,weight,ratio,ratio,geometric,portion,portion]
      by_cases hn : n = 0
      · simp [hn]
      have hp := NeZero.pos p
      field_simp
    simp only [he,Y.eval_mul,abs_mul,abs_of_nonneg (sq_nonneg ((p:ℝ)/n))]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  simp only [payment,flag_zero hx,zero_mul,mul_zero,Y.eval_const,abs_zero]
  positivity

theorem leg_error [NeZero p] (hc : Controlled Y (fun q => q.2) n B) (hb : 0 ≤ B)
    (ha : LegControl Y A n B) (hA : ∀ z w, |A z w| ≤ 1)
    (hy : Y.total = 1) (hn : 0 < n) (hk : k ≤ n) :
    |Y.eval (fun q => signedBias A k (place q.1) q.2)| ≤
    Y.eval (fun q => second k q.2) - 2*Y.eval (fun q => gramMass q.2) +
      moveError 2 k n p B := by
  have he := ha.payment_bound hb
  have hij : (0 : Fin 2) ≠ 1 := by decide
  have hs := hc.mixed (i := (0:Fin 2)) (j := 1) hb (fun X => splitScore (X 0) (X 1))
    (fun X f => flag (f.SameCycle (X 0) (X 1)))
    (fun X hx => split_test (root_mem X 0) (root_mem X 1) (hx.ne hij))
  have hh := Y.eval_close le_rfl (fun q _ => compare_signed hn hk hA q)
  rw [Y.eval_add,Y.eval_add,Y.const_eval hy,Y.const_eval hy,
    Y.eval_sub,Y.eval_sub,Y.eval_mul] at hh
  unfold moveError
  rw [abs_le] at he hs hh ⊢
  constructor <;> linarith only [hh.1,hh.2,he.1,he.2,hs.1]

theorem signed_mesh {L d : ℕ} [NeZero L] {Y : Weighted (Tip S (L^3))}
    (hy : Y.total = 1) (hd : 0 < d) (hl : d ≤ L) (hk : k ≤ L^2)
    (hc : Controlled Y (fun q => q.2) (duration L d) B)
    (ha : LegControl Y A (duration L d) B) (hA : ∀ z w, |A z w| ≤ 1) :
    |Y.eval (fun q => signedBias A k (place q.1) q.2)| ≤
    Y.eval (fun q => second k q.2) - 2*Y.eval (fun q => gramMass q.2) +
      exchangeCost L 2 d B := by
  have hh : Controlled Y (fun q => q.2) (duration L d) |B| := fun h => (hc h).trans (le_abs_self _)
  have hh' : LegControl Y A (duration L d) |B| := fun h => (ha h).trans (le_abs_self _)
  refine (leg_error hh (abs_nonneg _) hh' hA hy (Nat.succ_pos _)
    (hk.trans (duration_room hd hl))).trans (add_le_add le_rfl (le_trans ?_ (move_bound hd hl 2 B)))
  unfold moveError
  gcongr

end Mott.Marks
