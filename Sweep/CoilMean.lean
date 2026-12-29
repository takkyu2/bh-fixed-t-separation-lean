module

public import Sweep.CoilPart
public import Sweep.SoftCross

/-! # The universal comparison bill depends only on unselected current and geometry -/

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

variable [NeZero L] {N m : ℕ} {R : ℝ}

open Spray

variable (S : Spray α)

def arcSecond (q : α → ℝ) :=
  (blend ι S).eval fun a => arcPower (D.run a.1) (marks a.2) q

theorem mean_joint (hs : Covers D S) (q : α → ℝ) :
    (blend ι S).eval (fun a => jointValue D S q (kept D a)) =
      renewal D S q + 3 * arcSecond D S q + currentSquare D S q := by
  have hh := identity_cost D S hs q
  rw [Weighted.eval_add] at hh
  rw [show renewal D S q = (blend ι S).eval (fun a => kernelEnergy D S (kept D a) q)
    from rfl]
  simp only [jointValue,Weighted.eval_add,Weighted.eval_sub,Weighted.eval_mul,arcSecond,currentSquare]
  linarith only [hh]

def totalBill (Q J N m t L : ℕ) (R f X E : ℝ) :=
  (6 * f ^ 2 + basicFee Q J N m L) +
  2 * price Q J N * (4/3 * ((4*X + spending Q J m t L R) + 48018 * E)) + 4 * E

theorem actual_bill (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (hn : window Q L ≤ 2^N)
    (hl : spanFactor N ≤ L) (hm : 8*m+3 ≤ L) (hq : Crowded s Q) (hQ : 1 ≤ Q)
    (ht : 1 ≤ t) (ht' : t^32 ≤ L) (hR : 0 < R) (hL : R ≤ L)
    (ha : bulkRate Q R + 4 * coefficient Q J / t ≤ 1/8) (i : Axis) :
    renewal D S (q₃ i) + 3 * arcSecond D S (q₃ i) + currentSquare D S (q₃ i) ≤
      totalBill Q J N m t L R (flow (q₃ i) univ) (chargeMass s q₃ univ)
        (worst r (univ : Finset α) * exceptionRate D S r s Q m) := by
  have hh := (blend ι S).eval_mono fun a _ => joint_each D S hs hb
    (B := kept D a) (c := a.1) (P := marks a.2) rfl hr hp hu hf hJ hn hl hm hq hQ i
  rw [mean_joint D S hs,Weighted.eval_add,Weighted.eval_add,blend_const,
    Weighted.eval_mul,Weighted.eval_mul] at hh
  have he := mul_le_mul_of_nonneg_left
    (retained_cost D S hs hb hr hp hu hf hJ ht ht' hR hL ha hq hQ hm)
    (mul_nonneg zero_le_two (price_pos Q J N))
  unfold retainedMass at he
  unfold exceptionRate at he ⊢
  rw [Weighted.event_flag] at he ⊢
  unfold totalBill
  linarith only [he,hh]

end Mott.Wind.Resolvent
