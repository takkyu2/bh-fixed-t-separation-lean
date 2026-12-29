module

public import Sweep.GeoFlood

/-! # A positive sum over all attached exceptional subfamilies -/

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

def prize (A : S → Finset S) (X : Ω → Finset S) (w : Ω → ℝ) (n : ℕ)
    (P R : Finset S) (K : Finset Ω) (C : Finset (Finset S)) :=
  let T := flood A X P R K C
  if ∀ z ∈ K, Hits X T z then Real.exp (toll n * T.card) * ∏ z ∈ K, w z else 0

def grove (A : S → Finset S) (X : Ω → Finset S) (w : Ω → ℝ) (n : ℕ)
    (P R : Finset S) (H : Finset Ω) (C : Finset (Finset S)) :=
  ∑ K ∈ H.powerset, prize A X w n P R K C

omit [DecidableEq Ω] in
theorem prize_nonneg (hw : ∀ z, 0 ≤ w z) (A : S → Finset S) (X : Ω → Finset S)
    (n : ℕ) (P R : Finset S) (K : Finset Ω) (C : Finset (Finset S)) :
    0 ≤ prize A X w n P R K C := by
  unfold prize
  exact ite_nonneg (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => hw _)) le_rfl

omit [DecidableEq Ω] in
theorem prize_mono (hw : ∀ z, 0 ≤ w z) (A : S → Finset S) (X : Ω → Finset S)
    (n : ℕ) (P R : Finset S) (K : Finset Ω) :
    Monotone (prize A X w n P R K) := by
  intro C D he
  have ht : flood A X P R K C ⊆ flood A X P R K D := flood_mono he
  unfold prize
  dsimp only
  split
  next h =>
    have hh : ∀ z ∈ K, Hits X (flood A X P R K D) z := by
      intro z hz
      obtain ⟨y,hy,hx⟩ := h z hz
      exact ⟨y,ht hy,hx⟩
    rw [ite_eq_left hh]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card ht)) (toll_pos _).le)) (prod_nonneg fun _ _ => hw _)
  next => exact prize_nonneg hw _ _ _ _ _ _ _

omit [DecidableEq Ω] in
theorem grove_empty (A : S → Finset S) (X : Ω → Finset S) (w : Ω → ℝ) (n : ℕ)
    (H : Finset Ω) (C : Finset (Finset S)) (he : R ∩ P = ∅) :
    grove A X w n P R H C = 1 := by
  have hh (K : Finset Ω) : flood A X P R K C = ∅ := by
    apply subset_empty.mp
    exact flooded he.subset (by simp [Stable]) (by simp [Closed])
  unfold grove
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [prize,hh]
  intro K _ hK
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hK
  unfold prize
  dsimp only
  exact ite_eq_right fun h => by simpa [Hits,hh] using h z hz

omit [DecidableEq Ω] in
theorem grove_reads (A : S → Finset S) (X : Ω → Finset S) (w : Ω → ℝ) (n : ℕ)
    (P R U : Finset S) (H : Finset Ω) :
    Reads (incident U)ᶜ (grove A X w n (P \ U) R H) := by
  intro C D he
  exact sum_congr rfl fun _ _ => by simp only [prize,flood_equal he]

theorem sum_split (H : Finset Ω) (b : Ω → Prop) [DecidablePred b] (f : Finset Ω → ℝ) :
    ∑ I ∈ H.powerset, f I =
      ∑ J ∈ (H.filter b).powerset, ∑ K ∈ (H.filter (fun z => ¬ b z)).powerset, f (J ∪ K) := by
  rw [← sum_product' ]
  symm
  refine sum_bij (fun a _ => a.1 ∪ a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨J,K⟩ ha
    obtain ⟨hj,hk⟩ := mem_product.mp ha
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp hj).trans (filter_subset _ _))
      ((mem_powerset.mp hk).trans (filter_subset _ _)))
  · rintro ⟨J,K⟩ ha ⟨J',K'⟩ ha' he
    simp only [mem_product,mem_powerset] at ha ha'
    have aux {L M : Finset Ω} (hl : L ⊆ H.filter b)
        (hm : M ⊆ H.filter fun z => ¬b z) :
        (L ∪ M).filter b = L ∧ (L ∪ M).filter (fun z => ¬b z) = M := by
      have h₁ : ∀ z ∈ L, b z := fun z hz => (mem_filter.mp (hl hz)).2
      have h₂ : ∀ z ∈ M, ¬b z := fun z hz => (mem_filter.mp (hm hz)).2
      constructor <;> ext z <;> simp only [mem_filter,mem_union] <;> grind
    have h := aux ha.1 ha.2
    have h' := aux ha'.1 ha'.2
    change J ∪ K = J' ∪ K' at he
    rw [he] at h
    exact Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2)
  intro I hi
  have hh := mem_powerset.mp hi
  exact ⟨(I.filter b,I.filter fun z => ¬b z),mem_product.mpr
    ⟨mem_powerset.mpr (filter_subset_filter _ hh),mem_powerset.mpr (filter_subset_filter _ hh)⟩,
    filter_union_filter_not_eq _ _⟩

end Sweep.Geo
