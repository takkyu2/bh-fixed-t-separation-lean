module

public import Mathlib

/-! # Independent inclusion of a finite family of bonds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Bits
set_option synthInstance.maxSize 512

variable {E : Type} [DecidableEq E] {w : E → ℝ} {D A B : Finset E} {z : E}
  {f g : Finset E → ℝ}

def Valid (w : E → ℝ) := ∀ z, 0 ≤ w z ∧ w z ≤ 1

def mass (w : E → ℝ) (D A : Finset E) : ℝ :=
  ∏ e ∈ D, if e ∈ A then w e else 1 - w e

def avg (w : E → ℝ) (D : Finset E) (f : Finset E → ℝ) : ℝ :=
  ∑ A ∈ D.powerset, mass w D A * f A

theorem mass_nonneg (hw : Valid w) (D A : Finset E) : 0 ≤ mass w D A :=
  prod_nonneg fun e _ => ite_nonneg (hw e).1 (sub_nonneg.mpr (hw e).2)

theorem avg_nonneg (hw : Valid w) (h : ∀ A ⊆ D, 0 ≤ f A) : 0 ≤ avg w D f :=
  sum_nonneg fun _ ha => mul_nonneg (mass_nonneg hw _ _) (h _ (mem_powerset.mp ha))

theorem avg_congr (h : ∀ A ⊆ D, f A = g A) : avg w D f = avg w D g :=
  sum_congr rfl fun _ ha => congrArg (_ * ·) (h _ (mem_powerset.mp ha))

theorem avg_le (hw : Valid w) (h : ∀ A ⊆ D, f A ≤ g A) :
    avg w D f ≤ avg w D g := sum_le_sum fun _ ha =>
  mul_le_mul_of_nonneg_left (h _ (mem_powerset.mp ha)) (mass_nonneg hw _ _)

theorem avg_left (w : E → ℝ) (D : Finset E) (c : ℝ) (f : Finset E → ℝ) :
    avg w D (fun A => c * f A) = c * avg w D f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_right (w : E → ℝ) (D : Finset E) (c : ℝ) (f : Finset E → ℝ) :
    avg w D (fun A => f A * c) = avg w D f * c := by
  rw [avg,avg,sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem avg_add (w : E → ℝ) (D : Finset E) (f g : Finset E → ℝ) :
    avg w D (fun A => f A + g A) = avg w D f + avg w D g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_sum {ι : Type} (w : E → ℝ) (D : Finset E) (s : Finset ι)
    (f : ι → Finset E → ℝ) :
    avg w D (fun A => ∑ i ∈ s, f i A) = ∑ i ∈ s, avg w D (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem empty (w : E → ℝ) (f : Finset E → ℝ) : avg w ∅ f = f ∅ := by
  simp [avg,mass]

theorem toss (w : E → ℝ) (hz : z ∉ D) (f : Finset E → ℝ) :
    avg w (insert z D) f =
      (1-w z) * avg w D f + w z * avg w D (fun A => f (insert z A)) := by
  rw [avg,avg,avg,sum_powerset_insert hz,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun A ha => ?_
    have he : z ∉ A := fun h => hz (mem_powerset.mp ha h)
    rw [mass,prod_insert hz,ite_eq_right he,mass,mul_assoc]
  refine sum_congr rfl fun A _ => ?_
  rw [mass,prod_insert hz,ite_eq_left (mem_insert_self _ _),mul_assoc]
  congr 2
  unfold mass
  refine prod_congr rfl fun x hx => ?_
  simp [show x ≠ z by rintro rfl; contradiction]

theorem avg_const (w : E → ℝ) (D : Finset E) (c : ℝ) :
    avg w D (fun _ => c) = c := by
  induction D using Finset.induction_on with
  | empty => rw [empty]
  | @insert z D hz ih => rw [toss _ hz,ih]; ring

def Reads (B : Finset E) (f : Finset E → ℝ) : Prop :=
  ∀ A C, (∀ e ∈ B, e ∈ A ↔ e ∈ C) → f A = f C

theorem Reads.restrict (h : Reads B f) (w : E → ℝ) (hs : B ⊆ D) :
    avg w D f = avg w B f := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases he : D = B
    · rw [he]
    obtain ⟨e,he',hb⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩)
    have hh (A : Finset E) : f (insert e A) = f A :=
      h _ _ fun x hx => by simp [show x ≠ e by rintro rfl; contradiction]
    have he'' : B ⊆ D.erase e := subset_erase.mpr ⟨hs,hb⟩
    conv_lhs => rw [← insert_erase he',toss _ (notMem_erase _ _),funext hh]
    rw [ih _ (erase_ssubset he') he'']
    ring

theorem Reads.skip (h : Reads B f) (hz : z ∉ B) :
    (fun C => f (insert z C)) = f := by
  ext C
  exact h _ _ fun x hx => by simp [show x ≠ z by rintro rfl; contradiction]

theorem Reads.fix (h : Reads B f) (z : E) : Reads B (fun C => f (insert z C)) :=
  fun C F hc => h _ _ fun x hx => by simp [hc x hx]

theorem independent (w : E → ℝ) (D : Finset E) (hf : Reads A f) (hg : Reads B g)
    (hd : Disjoint A B) :
    avg w D (fun C => f C * g C) = avg w D f * avg w D g := by
  induction D using Finset.induction_on generalizing f g with
  | empty => simp only [empty]
  | @insert z D hz ih =>
    rw [toss _ hz,toss _ hz,toss _ hz,ih hf hg,ih (hf.fix z) (hg.fix z)]
    by_cases h : z ∈ A
    · rw [hg.skip (disjoint_left.mp hd h)]
      ring
    rw [hf.skip h]
    ring

theorem product {ι : Type} (w : E → ℝ) (D : Finset E)
    (I : Finset ι) (s : ι → Finset E) (F : ι → Finset E → ℝ)
    (hh : ∀ i ∈ I, Reads (s i) (F i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (s i) (s j)) :
    avg w D (fun C => ∏ i ∈ I, F i C) = ∏ i ∈ I, avg w D (F i) := by
  induction I using Finset.induction_on with
  | empty => simp only [prod_empty,avg_const]
  | @insert i I hi ih =>
    have hs := subset_insert i I
    have hm := mem_insert_self i I
    have h : Reads (I.biUnion s) (fun C => ∏ j ∈ I, F j C) := by
      intro C C' he
      exact prod_congr rfl fun j hj => hh j (hs hj) C C' fun x hx =>
        he x (mem_biUnion.mpr ⟨j,hj,hx⟩)
    have h' : Disjoint (s i) (I.biUnion s) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨j,hj,he⟩ := mem_biUnion.mp hx'
      exact disjoint_left.mp (hd i hm j (hs hj) (by rintro rfl; contradiction)) hx he
    simp only [prod_insert hi]
    rw [independent _ _ (hh _ hm) h h',ih (fun j hj => hh _ (hs hj))
      (fun j hj k hk => hd j (hs hj) k (hs hk))]

end Sweep.Bits
