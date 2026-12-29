module

public import Sweep.MarginEmbed

/-! # A common isolated patch for local averages on any sufficiently large tori -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags Book Catalogue
variable {R J L M K n m d : ℕ} [NeZero L] [NeZero M] [NeZero K] {τ : Type}
  {hl : width R ≤ L} {hm : width R ≤ M} {hk : 2 ≤ K} {cal : Calendar τ m d}
  {f : Survey R K n m → ℝ} {u : Site L} {h h' r t : ℝ}

variable (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
  (H' : Dilute (cubicGraph M) K n m (cubicRates M r) t)
  (hh : |h| ≤ 1/8) (hh' : |h'| ≤ 1/8)
  (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
  (hz' : chargeMean (cubicGraph M) K n m (cubicRates M r) t h' = 0)
  (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1)


def localRead (hd : width R ≤ width J) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (f : Survey R K n m → ℝ) (r h t : ℝ) :=
  (catalog (cubicGraph (width J)) K n m).localMean (closedW (cubicRates (width J) r) h t)
    (sheet m (core (width J))) (meanOn hd hk cal f (Patch.origin J))

theorem localRead_eq (hd : width R ≤ width J) (hj : width J ≤ L)
    (hk : 2 ≤ K) (cal : Calendar τ m d) (f : Survey R K n m → ℝ) (r h t : ℝ) :
    (catalog (cubicGraph L) K n m).localMean (closedW (cubicRates L r) h t)
      ((sheet m (core (width J))).map (cell (locate (centred hj u)) m))
      (meanOn (hd.trans hj) hk cal f u) = localRead hd hk cal f r h t :=
  (same_cube (centred hj u) r).evaluate h t
    (fun A _ => meanOn_map _ (lift_point hd hj u) hk cal f A)

include hf in
theorem meanOn_local (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d) (u : Site L) :
    (catalog (cubicGraph L) K n m).Local (sheet m (ball u R)) (meanOn hl hk cal f u) :=
  Local.average (unif _) (unif_total _)
    (g := fun i A => observe hl hk cal f u (A,i)) (observe_reads hl hk cal hf u)

include hh hh' hf in
theorem read_grand (hd : width R ≤ width J) (hj : width J ≤ L)
    (hk : 2 ≤ K) (cal : Calendar τ m d) (u : Site L)
    {b : ℝ} (hb : 1 ≤ b) (he : elapsed n m t * |h-h'| ≤ b * Real.exp (-(J:ℝ))) :
    |(grand H h).eval (meanOn (hd.trans hj) hk cal f u) -
      localRead hd hk cal f r h' t| ≤ b * pairSlack m R J := by
  have ha : Close.anchored (Patch.radius u) R (sheet m (ball u R)) :=
    fun _ hc => Nat.cast_le.mpr (mem_ball.mp (mem_product.mp hc).2)
  have hw := Real.exp_pos (-(J:ℝ))
  have hs := H.local_grand hh hh' (radial u) (fun _ => Nat.cast_nonneg _)
    (cover_cells hj u) he (le_mul_of_one_le_left hw.le hb)
    (Nat.cast_nonneg _) ha (meanOn_local hf (hd.trans hj) hk cal u)
  rw [localRead_eq] at hs
  rw [grand,grand_eval]
  refine hs.trans ?_
  rw [pairSlack,← mul_assoc b,← mul_assoc b]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) ((ball_count (hd.trans hj) u m).trans
      (Nat.le_mul_of_pos_left _ (by decide)))) (mul_nonneg (zero_le_one.trans hb) hw.le))
    (Real.exp_pos _).le

end Mott.Spatial
