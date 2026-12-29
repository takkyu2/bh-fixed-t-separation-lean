module

public import Sweep.MarkCash

/-! # Absorbing the principal drift without paying for the size of the retained current -/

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


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Spray

variable (S : Spray α)

theorem mark_cancel {a M W T N Z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    2*a*W^2 + 2*M*(T-N-Z) - M^2 ≤
      4 * T^2 + 4 * N^2 + 6 * (M-W)^2 + 4 * (Z-a*W)^2 := by
  have he : (a*(M-W))^2 ≤ (M-W)^2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [ha,ha'])
  linarith only [he,mul_le_of_le_one_left (sq_nonneg (M-W)) ha',
    sq_nonneg (M-4*T),sq_nonneg (M+4*N),sq_nonneg (M+4*(Z-a*W)),
    sq_nonneg (M+4*a*(M-W))]

theorem mark_compare (hs : Covers D S) (hb : D.Built) (hr : ∀ z, S.p z = r)
    (hp : 0 < r) (hu : r ≤ 1/2) (c : Toss ι) (P : Finset α) (q : α → ℝ)
    (hn : 1 ≤ r * #(corePart D Q (mesh (D.run c) P))) :
    let B := mesh (D.run c) P
    let A := corePart D Q B
    account D S Q c P q ≤ kernelEnergy D S A (centered S q A) +
      4 * flow q univ ^ 2 + 4 * flow q (skipped D Q c P)^2 + 6 * flow q (B \ A)^2 +
      4 * (kernelTrace D S A q - principal S r A * flow q A)^2 := by
  let B := mesh (D.run c) P
  let A := corePart D Q B
  have hc := mesh_invariant (core_isolated D (c := c) (P := P) rfl Q).2.1
  have hv : 1 ≤ flow S.p A := by
    simp only [flow,hr,sum_const,nsmul_eq_mul]
    rwa [mul_comm]
  have ha : 0 ≤ principal S r A := div_nonneg (by linarith)
    (mul_nonneg zero_le_two (zero_le_one.trans hv))
  have ha' : principal S r A ≤ 1 :=
    (div_le_iff₀ (by linarith only [hv] : 0 < 2 * flow S.p A)).mpr (by linarith)
  have he : kernelEnergy D S A q =
      kernelEnergy D S A (centered S q A) + 2 * principal S r A * flow q A^2 := by
    rw [centered_energy D S hs hb hc (fun z => Or.inr (hr z))]
    simp only [principal,average,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  have hd : flow q (B \ A) = flow q B - flow q A := sum_sdiff_eq_sub (core_subset D Q B)
  change kernelEnergy D S A q + 2 * flow q B *
    (flow q univ - flow q (skipped D Q c P) - kernelTrace D S A q) - flow q B ^ 2 ≤ _
  rw [he,hd]
  linarith only [mark_cancel (M := flow q B) (W := flow q A) (T := flow q univ)
    (N := flow q (skipped D Q c P)) (Z := kernelTrace D S A q) ha ha']

end Mott.Wind.Resolvent
