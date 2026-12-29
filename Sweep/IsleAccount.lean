module

public import Sweep.IsleEvent

/-! # Controlling both omitted sets simultaneously in the spatial renewal estimate -/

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

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)

omit [NeZero L] in
theorem crowded_card (hs : Crowded s Q) (B : Finset α) :
    (#B:ℝ) ≤ Q * (L:ℝ)^3 := by
  refine (Nat.cast_le.mpr (card_le_univ _)).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,site_card,Nat.cast_pow]
    using hs.sum (fun _ => 1) (fun _ => zero_le_one)

def spending (Q J m t L : ℕ) (R : ℝ) :=
  (67584000 * (Q:ℝ)^2 * (m:ℝ)^2 + 3 * Q + 4 * background Q J t + 3 * R^2 * (Q:ℝ)^2)
    * (L:ℝ)^3

theorem spending_pos (Q J m t L : ℕ) (R : ℝ) : 0 ≤ spending Q J m t L R := by
  have := background_pos Q J t
  unfold spending
  positivity

theorem account_fold (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L)
    (hR : 0 < R) (hL : R ≤ L) (ha : bulkRate Q R + 4 * coefficient Q J / t ≤ 1/8)
    (hq : Crowded s Q) (hQ : 1 ≤ Q) (hm : 8*m+3 ≤ L)
    (hc : mesh (D.run c) P = B) :
    tested R s q₃ (account D S m c P) + 3 * R^2 * (Q:ℝ)^2 * (L:ℝ)^3 ≤
      (4 * chargeMass s q₃ univ + spending Q J m t L R) + (1/4) * chargeMass s q₃ B +
      48018 * worst r (univ : Finset α) * flag (outlier D r s Q m c B) := by
  have hm' := mesh_invariant (isolated_rest D hc (core_isolated D hc m)).2.1
  have he (A : Finset α) (h : mesh (D.run c) A = A)
      (hp : ∀ i, primitiveOn (D.run c) A (q₃ i) m) :
      chargeMass s q₃ A ≤ 6144000 * Q * (m:ℝ)^2 * (Q * (L:ℝ)^3) := by
    exact (primitive_vector h hp (hf.1 c) hq hQ).trans
      (mul_le_mul_of_nonneg_left (crowded_card hq A) (by positivity))
  have hb' := he _ hm' (primitive_outside D hb hc hf hm)
  have hc' := he _ (skipped_closed D m c P) (fun i => primitive_skipped D hb hf hm i c P)
  have hh := account_all D S hs hb hr hp hu hf hJ ht hl hR hL ha hc m
  unfold driftOverhead at hh
  unfold spending
  linarith only [hh,hb',hc']

end Mott.Wind.Resolvent
