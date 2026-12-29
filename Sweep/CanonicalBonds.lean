module

public import Sweep.GeoMarker

/-! # Exponential cluster bound after returning to fixed particle number -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Neutral
set_option synthInstance.maxSize 512

open Mott Mott.Catalogue Sweep.Bits
variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {Q : Ω → ℤ} {D : Finset V} {A B K T : Finset Ω} {w : Ω → ℝ}
variable {S : Type} [Fintype S] [DecidableEq S] {X : Ω → Finset S}
  {N : S → Finset S} {d : Ω → ℝ} {n : ℕ} {c : ℝ}

open Geo

def weigh (N : S → Finset S) (X : Ω → Finset S) (d : Ω → ℝ) (x : S)
    (n : ℕ) (T A : Finset Ω) :=
  avg fair (A ∩ T) (fun M => Geo.marker N X d x n (A \ T) (M.image X))

def markPay (N : S → Finset S) (X : Ω → Finset S) (d : Ω → ℝ) (x : S)
    (n : ℕ) (K J : Finset Ω) :=
  avg fair J (fun M => prize N X (fun z => Real.exp (d z)) n univ {x} K (M.image X))

theorem weigh_le (ha : A ∈ F.bags D) (x : S) (T : Finset Ω) :
    weigh N X d x n T A ≤ ∑ K ∈ (F.objects D \ T).powerset,
      flag (K ⊆ A) * markPay N X d x n K (A ∩ T) := by
  have hs : A \ T ⊆ F.objects D \ T := sdiff_subset_sdiff (F.mem_bags.mp ha).1 (Subset.refl _)
  let f := fun K (M : Finset Ω) => flag (K ⊆ A \ T) *
    prize N X (fun z => Real.exp (d z)) n univ {x} K (M.image X)
  refine le_trans (avg_le fair_valid (fun M _ => marker_upper hs N X d x n (M.image X))) ?_
  rw [avg_sum _ _ _ f]
  refine sum_le_sum fun K hk => le_of_eq ?_
  have he : K ⊆ A \ T ↔ K ⊆ A :=
    ⟨fun h => h.trans sdiff_subset,fun h z hz => mem_sdiff.mpr
      ⟨h hz,(mem_sdiff.mp (mem_powerset.mp hk hz)).2⟩⟩
  unfold f
  rw [avg_left,he]
  rfl

theorem total_charge (hw : ∀ z, 0 ≤ w z) (Q : Ω → ℤ) (x : S) (T : Finset Ω) :
    F.massOn w D (fun A => weigh N X d x n T A * flag (charge Q A = 0)) ≤
      ∑ K ∈ (F.objects D \ T).powerset,
        locked F w Q D K T (markPay N X d x n K) := by
  unfold locked massOn
  rw [sum_comm (s := (F.objects D \ T).powerset)]
  refine sum_le_sum fun A ha => ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (weigh_le (N := N) (X := X) (d := d) (n := n) F ha x T)
      (flag_nonneg _)) (prod_nonneg fun _ _ => hw _)).trans_eq ?_
  rw [sum_mul,mul_sum]
  exact sum_congr rfl fun K _ => by ring

theorem pay_bound (hw : ∀ z, 0 ≤ w z) (ht : ∀ z ∈ T, Q z = 0)
    (hs : ∀ y, ∑ z ∈ group X T y, w z ≤ 2*Real.log (9/7))
    (hc : ∀ q, F.coeff w Q D q ≤ c * F.coeff w Q D 0) (hK : K ⊆ F.objects D \ T)
    (x : S) :
    locked F w Q D K T (markPay N X d x n K) ≤
      c * F.coeff w Q D 0 * avg coin univ (prize N X (boost w d) n univ {x} K) := by
  have hd : Disjoint K T := disjoint_left.mpr fun z hz => (mem_sdiff.mp (hK hz)).2
  have hp := fun z : Ω => (Real.exp_pos (d z)).le
  refine (compare F hw ht hd hs hc
    (prize_nonneg hp N X n univ {x} K) (prize_mono hp N X n univ {x} K)).trans_eq ?_
  rw [funext (prize_scale N X w d x n K),avg_left,mul_assoc]

theorem canonical [AddCommGroup S] (frame : Frame N)
    (hn : initialCost * ratio^(n+1) ≤ 1/8)
    (hw : ∀ z, 0 ≤ w z) (ht : ∀ z ∈ T, Q z = 0)
    (hs : ∀ y, ∑ z ∈ group X T y, w z ≤ 2*Real.log (9/7))
    (hc : ∀ q, F.coeff w Q D q ≤ c * F.coeff w Q D 0)
    (hf : ∀ y, Cluster.fee X (boost w d) (F.objects D \ T) y ≤ toll n)
    (x : S) :
    F.massOn w D (fun A => weigh N X d x n T A * flag (charge Q A = 0)) ≤
      c * Real.exp (1/2) * F.coeff w Q D 0 := by
  have he := (F.coeff_nonneg hw Q D 0).trans (hc 0)
  refine (total_charge F hw Q x T).trans ?_
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (percolation frame hn (boost_pos hw d) hf x) he)
  rw [mul_sum]
  exact sum_le_sum fun K hk => pay_bound F hw ht hs hc (mem_powerset.mp hk) x

end Sweep.Neutral
