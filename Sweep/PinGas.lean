module

public import Sweep.PinSpots
public import Sweep.ProductTags
public import Sweep.TagSample

/-! # Shifted charge and repulsive comparison with fixed initial sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K q : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

variable [NeZero K] {G : Vicinity S}

def tested (k : ℕ) (B : Matrix S S ℝ) (t : ℝ) (π : Equiv.Perm (Config S k))
    (q : Config S k → ℝ) (A : Finset (Film S K n m)) :=
  visit (run (run (tag k B t)) (loads A)) π q

theorem test_gas (hn : Fintype.card S = k+p)
    (hs : Supported G B) (hd : ∀ x, B x x = 0) (h t : ℝ)
    (π : Equiv.Perm (Config S k)) (q : Config S k → ℝ) :
    (∑ z : Film S K n m, pinned (period K n m B h t) p z *
       visit (excursion k B t z) π q) =
      (catalog G K n m).massOn (closedW B h t) univ
        (fun A => flag (Catalogue.charge excess A = -(k:ℤ)) * tested k B t π q A) := by
  have he := film_gas (h := h) (t := t) hs hd univ
    (fun (A : Finset (Film S K n m)) j => flag (j = -(k:ℤ)) * tested k B t π q A)
  simp only [subset_univ,ite_true] at he
  unfold Catalogue.charge
  rw [← he]
  refine sum_congr rfl fun z _ => ?_
  rw [pinned_charge hn,mul_assoc]
  by_cases hz : closedW B h t z = 0
  · simp [hz]
  rw [tested,loads_pieces (film_routed hs hz)]
  rfl

variable {L : ℕ} {r : ℝ}

def rootedTwin (x y : Site L) (k : ℕ) (r t : ℝ) (A : Finset (Film (Site L) K n m)) :=
  tested _ (cubicRates L r) t (pairTurn _ (k+1)) (pinTwo x y k) A

theorem root_test (x : Site L) (k : ℕ) (r t : ℝ) :
    tested (n := n) (m := m) (K := K) (k+1) (cubicRates L r) t (turn _ _) (atSite x 0) =
      rootedWeight x k r t := by
  funext A
  simp [tested,visit,atSite,flag,rootedWeight,diagonalAt,mul_ite]

theorem rootedTwin_le (hr : 0 ≤ r) (ht : 0 ≤ t) (x y : Site L) (k : ℕ)
    (A : Finset (Film (Site L) K n m)) :
    rootedTwin x y k r t A ≤ rootedWeight x k r t A * rootedWeight y k r t A := by
  have hu := PairUpper.run (loads A) (fun p => PairUpper.run p (tag_pair (rates_nn hr) ht (k+1)))
  unfold rootedTwin tested visit rootedWeight diagonalAt
  rw [← Equiv.sum_comp (bundle (Site L) (finSumFinEquiv (m:=k+1) (n:=k+1))),
    Fintype.sum_prod_type,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [pair_turn,pin_at]
  by_cases ha : a 0 = x <;> by_cases hb : b 0 = y <;> simp [ha,hb,flag]
  exact hu.bound _ _ _ _

end Mott.Tags
