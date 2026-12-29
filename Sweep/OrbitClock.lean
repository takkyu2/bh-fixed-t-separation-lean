module

public import Sweep.OrbitRise

/-! # Accumulating the level difference along a bounded number of time rows -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Atlas.Stack
set_option synthInstance.maxSize 512


variable {m M : ℕ} {w δ : ℝ}

theorem along_rows (F : Fin (M+1) → ℝ)
    (h : ∀ u : Fin M, F u.succ ≤ (if u.castSucc = 0 then w else F u.castSucc) + 2*δ)
    (hd : 0 ≤ δ) (i : Fin (M+1)) (hi : i ≠ 0) : F i ≤ w + M * (2*δ) := by
  suffices ∀ n, ∀ i : Fin (M+1), i.val = n → i ≠ 0 → F i ≤ w + n * (2*δ) by
    exact (this _ i rfl hi).trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) (by positivity)) _)
  intro n
  induction n with
  | zero =>
    intro i he hi; exact (hi (Fin.ext he)).elim
  | succ n ih =>
    intro v hv _
    let u : Fin M := ⟨n,by omega⟩
    have he : v = u.succ := Fin.ext hv
    rw [he,Nat.cast_succ]
    have hu := h u
    split at hu
    next hh =>
      have hn : n = 0 := congrArg Fin.val hh
      rw [hn,Nat.cast_zero,zero_add,one_mul]; exact hu
    next hh => linarith only [ih u.castSucc rfl hh,hu]

open scoped Fin.NatCast
theorem circle_rise (a : Fin m) (F : Fin m → ℝ)
    (h : ∀ i, F (finRotate m i) ≤ F i + δ)
    (hd : 0 ≤ δ) (j : Fin m) : F j ≤ F a + m * δ := by
  let _ : NeZero m := ⟨(Fin.pos a).ne'⟩
  have he (n : ℕ) : F (a + (n:Fin m)) ≤ F a + n * δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,← finRotate_apply]
      linarith only [h (a+(n:Fin m)),ih]
  have ha := he (j-a).val
  rw [show ((j-a).val : Fin m) = j-a by rw [Fin.natCast_eq_mk (j-a).isLt],add_sub_cancel] at ha
  exact ha.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (j-a).isLt.le) hd) _)

end Mott.Atlas.Stack
