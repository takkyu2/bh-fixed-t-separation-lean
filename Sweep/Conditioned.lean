module

public import Sweep.GeoGrove
public import Sweep.Deletion
public import Sweep.BondProjection

/-! # Conditioning splits off a downward closed family of neutral objects -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Neutral
set_option synthInstance.maxSize 512

open Mott Mott.Catalogue Sweep.Bits
variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {Q : Ω → ℤ} {D : Finset V} {A B K T : Finset Ω} {w : Ω → ℝ}

def locked (w : Ω → ℝ) (Q : Ω → ℤ) (D : Finset V) (K T : Finset Ω)
    (f : Finset Ω → ℝ) := F.massOn w D (fun A =>
      (flag (K ⊆ A) * flag (charge Q A = 0)) * f (A ∩ T))

def allowed (D : Finset V) (B A : Finset Ω) := flag (A ∪ B ∈ F.bags D)

theorem decreasing (D : Finset V) (B : Finset Ω) : Antitone (allowed F D B) :=
  fun _ _ h => flag_mono (fun he => F.bags_subset he (union_subset_union_left h))

theorem split_mass (w : Ω → ℝ) (D : Finset V) (T : Finset Ω) (f : Finset Ω → ℝ) :
    F.massOn w D f =
    ∑ B ∈ (F.objects D \ T).powerset, ∑ A ∈ T.powerset,
      (∏ z ∈ A ∪ B, w z) * (allowed F D B A * f (A ∪ B)) := by
  have he : F.bags D ⊆ (T ∪ F.objects D).powerset :=
    fun I hi => mem_powerset.mpr ((F.mem_bags.mp hi).1.trans subset_union_right)
  let g := fun I => (∏ z ∈ I, w z) * (flag (I ∈ F.bags D) * f I)
  have h : F.massOn w D f = ∑ I ∈ (T ∪ F.objects D).powerset, g I := by
    refine Eq.trans (sum_congr (s₁ := F.bags D) (f := fun I => (∏ z ∈ I, w z) * f I)
      (g := g) rfl fun I hi => by simp only [g,flag_one hi,one_mul]) ?_
    exact sum_subset he fun I _ hi => by simp only [flag_zero hi,zero_mul,mul_zero]
  have h₁ : (T ∪ F.objects D).filter (· ∈ T) = T := by ext; simp
  have h₂ : (T ∪ F.objects D).filter (fun z => z ∉ T) = F.objects D \ T := by
    ext; simp; tauto
  rw [h,Geo.sum_split _ (· ∈ T),h₁,h₂,sum_comm]
  rfl

omit [Fintype Ω] in
theorem locks (ht : ∀ z ∈ T, Q z = 0) (hd : Disjoint K T)
    (ha : A ⊆ T) (hb : Disjoint B T) :
    (K ⊆ A ∪ B ↔ K ⊆ B) ∧ charge Q (A ∪ B) = charge Q B ∧ (A ∪ B) ∩ T = A := by
  have hh : Disjoint A B := hb.symm.mono_left ha
  refine ⟨⟨fun e z hz => (mem_union.mp (e hz)).resolve_left (fun h =>
      disjoint_left.mp hd hz (ha h)),fun e => e.trans subset_union_right⟩,?_,?_⟩
  · rw [charge,sum_union hh,sum_eq_zero (fun z hz => ht _ (ha hz)),zero_add]; rfl
  ext z
  simp only [mem_inter,mem_union]
  exact ⟨fun h => h.1.resolve_right (fun h' => disjoint_left.mp hb h' h.2),
    fun h => ⟨.inl h,ha h⟩⟩

def scale (w : Ω → ℝ) (Q : Ω → ℤ) (K T B : Finset Ω) :=
  (∏ z ∈ B, w z) * (flag (K ⊆ B) * flag (charge Q B = 0)) * ∏ z ∈ T, (1+w z)

omit [Fintype Ω] [DecidableEq Ω] in
theorem scale_pos (hw : ∀ z, 0 ≤ w z) (Q : Ω → ℤ) (K T B : Finset Ω) :
    0 ≤ scale w Q K T B :=
  mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => hw _)
    (mul_nonneg (flag_nonneg _) (flag_nonneg _)))
      (prod_nonneg fun _ _ => add_nonneg zero_le_one (hw _))

theorem locked_sum (hw : ∀ z, 0 ≤ w z) (ht : ∀ z ∈ T, Q z = 0) (hd : Disjoint K T)
    (D : Finset V) (f : Finset Ω → ℝ) :
    locked F w Q D K T f = ∑ B ∈ (F.objects D \ T).powerset, scale w Q K T B *
      avg (odds w) T (fun A => allowed F D B A * f A) := by
  rw [locked,split_mass F w D T]
  refine sum_congr rfl fun B hb => ?_
  have e : Disjoint B T :=
    disjoint_left.mpr fun z hz => (mem_sdiff.mp (mem_powerset.mp hb hz)).2
  rw [scale,mul_assoc (∏ z ∈ B, w z) _ _,mul_assoc, mul_assoc,← scaled hw,mul_sum,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  have hi := mem_powerset.mp ha
  obtain ⟨h₁,h₂,h₃⟩ := locks ht hd hi e
  rw [prod_union (e.symm.mono_left hi),h₁,h₂,h₃]
  ring

end Sweep.Neutral
