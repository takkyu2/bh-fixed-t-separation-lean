module

public import Sweep.GeoGrove

/-! # One exploration step with all intersecting hyperedges exposed together -/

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

def touched (X : Ω → Finset S) (U : Finset S) (H : Finset Ω) := H.filter (Hits X U)
def unseen (X : Ω → Finset S) (U : Finset S) (H : Finset Ω) :=
  H.filter fun z => ¬Hits X U z

def next (A : S → Finset S) (X : Ω → Finset S) (w : Ω → ℝ) (n : ℕ)
    (P R : Finset S) (H : Finset Ω) (t : Finset S × Finset S) (C : Finset (Finset S)) :=
  Real.exp (toll n * t.1.card) *
    ∑ J ∈ (touched X t.1 H).powerset, (∏ z ∈ J, w z) *
      grove A X w n (P \ t.1) (queue X R t.1 t.2 J) (unseen X t.1 H) C

theorem prize_split (hw : ∀ z, 0 ≤ w z) (hp : ∀ z ∈ H, X z ⊆ P)
    (hed : EdgeBound A C U B) (hJ : J ⊆ touched X U H) (hK : K ⊆ unseen X U H)
    (n : ℕ) (R : Finset S) :
    prize A X w n P R (J ∪ K) C ≤ Real.exp (toll n * U.card) *
      ((∏ z ∈ J, w z) * prize A X w n (P \ U) (queue X R U B J) K C) := by
  have hh : ∀ z ∈ K, ¬ Hits X U z := fun z hz => (mem_filter.mp (hK hz)).2
  have hd : Disjoint J K := disjoint_left.mpr fun z hj hk => hh _ hk (mem_filter.mp (hJ hj)).2
  let T := flood A X P R (J ∪ K) C
  let T' := flood A X (P \ U) (queue X R U B J) K C
  have hs : T ⊆ U ∪ T' := flood_split hed
    (fun z hz => hp _ (mem_filter.mp (hJ hz)).1) hh
  by_cases h : ∀ z ∈ J ∪ K, Hits X T z
  · have h' : ∀ z ∈ K, Hits X T' z := by
      intro z hz
      obtain ⟨y,hy,he⟩ := h z (mem_union_right _ hz)
      exact ⟨y,(mem_union.mp (hs hy)).resolve_left (fun hu => hh z hz ⟨y,hu,he⟩),he⟩
    have hh₁ : prize A X w n P R (J ∪ K) C =
        Real.exp (toll n*T.card) * ∏ z ∈ J ∪ K, w z := ite_eq_left h
    have hh₂ : prize A X w n (P \ U) (queue X R U B J) K C =
        Real.exp (toll n*T'.card) * ∏ z ∈ K, w z := ite_eq_left h'
    rw [hh₁,hh₂,prod_union hd]
    have h₁ : (T.card:ℝ) ≤ U.card + (T'.card:ℝ) := by
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ (toll_pos n).le)
    rw [mul_add,Real.exp_add] at h₂
    refine le_trans (mul_le_mul_of_nonneg_right h₂ (mul_nonneg
      (prod_nonneg (s := J) fun z _ => hw z) (prod_nonneg (s := K) fun z _ => hw z))) ?_
    exact le_of_eq (by ring)
  have he : prize A X w n P R (J ∪ K) C = 0 := ite_eq_right h
  rw [he]
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (prod_nonneg fun _ _ => hw _)
    (prize_nonneg hw _ _ _ _ _ _ _))

theorem grove_split (hw : ∀ z, 0 ≤ w z) (hp : ∀ z ∈ H, X z ⊆ P)
    (n : ℕ) (x : S) (C : Finset (Finset S)) (R : Finset S) (A : S → Finset S) :
    grove A X w n P R H C ≤ next A X w n P R H (peek A x n C) C := by
  unfold grove next
  rw [sum_split H (Hits X (zone A x n C)) (fun K => prize A X w n P R K C),mul_sum]
  refine sum_le_sum fun J hj => ?_
  rw [grove,mul_sum,mul_sum]
  exact sum_le_sum fun K hk => prize_split hw hp (fun _ he _ hj => frontier he hj)
    (mem_powerset.mp hj) (mem_powerset.mp hk) n R

omit [DecidableEq Ω] in
theorem next_reads (A : S → Finset S) (X : Ω → Finset S) (w : Ω → ℝ) (n : ℕ)
    (P R : Finset S) (H : Finset Ω) (t : Finset S × Finset S) :
    Reads (incident t.1)ᶜ (next A X w n P R H t) := by
  intro C D he
  unfold next
  exact congrArg (_ * ·) (sum_congr rfl fun J _ =>
    congrArg (_ * ·) (grove_reads _ _ _ _ _ _ _ _ C D he))

theorem restart (hw : ∀ z, 0 ≤ w z) (hp : ∀ z ∈ H, X z ⊆ P)
    (n : ℕ) (x : S) (R : Finset S) (A : S → Finset S) :
    avg coin univ (grove A X w n P R H) ≤
      avg coin univ (fun C => avg coin univ (next A X w n P R H (peek A x n C))) := by
  refine (avg_le coin_valid (fun C _ => grove_split hw hp n x C R A)).trans_eq ?_
  exact resample coin (peek A x n) (fun t => incident t.1) (fun _ _ h => peek_agrees h)
    (next A X w n P R H) (next_reads _ _ _ _ _ _ _)

end Sweep.Geo
