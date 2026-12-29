module

public import Sweep.RoundSize

/-! # Uniform contact estimate for two stopped prefixes with distinct starting pins -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}




omit [Fintype ι] in
theorem expanded_rate (hb : D.Built)
    (hu : U ⊆ mesh (D.run c) P) (hv : V ⊆ mesh (D.run c) P)
    (h : A ⊆ U) (h' : B ⊆ V) (he : #(U \ A) ≤ F) (he' : #(V \ B) ≤ F) :
    |touchDensity D P c * #U * #V - touchDensity D P c * #A * #B| ≤ 2 * F := by
  let r := touchDensity D P c
  have hp : 0 ≤ r := touchDensity_pos _ _ _
  have hl : ∀ T ⊆ mesh (D.run c) P, r * #T ≤ 1 := fun _ ht =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ht)) hp).trans (touchDensity_le D hb _ _)
  have ha := expanded_size h he
  have hb' := expanded_size h' he'
  have ht (T : Finset α) (ht : T ⊆ mesh (D.run c) P)
      (x y : ℝ) (h₁ : x ≤ y) (h₂ : y ≤ x+F) :
      r * #T * (y-x) ≤ F :=
    (mul_le_of_le_one_left (sub_nonneg.mpr h₁) (hl T ht)).trans (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul (mul_le_mul_of_nonneg_left ha.1 hp) hb'.1 (Nat.cast_nonneg _)
      (mul_nonneg hp (Nat.cast_nonneg _))))]
  change r * #U * #V - r * #A * #B ≤ _
  linarith only [ht V hv _ _ ha.1 ha.2,ht A (h.trans hu) _ _ hb'.1 hb'.2]

def pairContact (f : Perm α) (P : Finset α) (n : ℕ) (x y : α) :=
  bridges D (Mott.Marks.start f P n x) (Mott.Marks.start f P n y)

omit [NeZero L] in
theorem pair_contact (hb : D.Built) (hQ : 1 ≤ Q)
    (ho : openings D s Q m F U c) (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ)
    (hR : 0 ≤ R) (ht : touchNoise D s Q m U c ≤ R^2)
    (h : P ⊆ U) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) (n : ℕ) :
    let f := D.run c
    |pairContact D f P n x y - touchDensity D U c * #(Mott.Marks.start f P n x) *
      #(Mott.Marks.start f P n y)| ≤ 4 * touchLoss U m R ρ + 4*F := by
  intro f
  have hd : Disjoint (startsAt f P U n x) (startsAt f P U n y) :=
    (Mott.Marks.separate hx hy hn).mono inter_subset_left inter_subset_left
  have hv : 0 < (#(mesh f U):ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,marked _ _ (h hx)⟩)
  have ha := touch_factor D hb hQ ho hρ hp hR ht inter_subset_right inter_subset_right hd hv
  have hl := rounded_bound h ho.1 x n
  have hr := rounded_bound h ho.1 y n
  have he := bridges_expand D hb (prefix_below hx h) (prefix_below hy h) hl hr
  have hg := expanded_rate D hb (P := U) (c := c)
    (span_subset _ _ _) (span_subset _ _ _) (prefix_below hx h) (prefix_below hy h) hl hr
  unfold pairContact
  unfold f at ha ⊢
  unfold rounded startsAt at he hg
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp he).1,
    (abs_le.mp he).2,(abs_le.mp hg).1,(abs_le.mp hg).2]

end Mott.Wind.Resolvent
