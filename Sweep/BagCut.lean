module

public import Sweep.BagScale

/-! # Equivalence of suppressing crossing weights and restricting the gas to a domain -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  (F : Catalogue V Ω) {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

def confine (D : Finset V) (w : Ω → ℝ) (p : Ω) := if F.supp p ⊆ D then w p else 0

omit [DecidableEq Ω] [Fintype Ω] [Fintype V] in
theorem confine_nonneg (hw : ∀ p, 0 ≤ w p) (D : Finset V) (p : Ω) :
    0 ≤ F.confine D w p := by unfold confine; split <;> simp [hw]

omit [DecidableEq Ω] [Fintype Ω] [Fintype V] in
theorem confine_le (hw : ∀ p, 0 ≤ w p) (D : Finset V) (p : Ω) :
    F.confine D w p ≤ w p := by unfold confine; split <;> simp [hw]

theorem confine_integral (D : Finset V) (w : Ω → ℝ) (f : Finset Ω → ℝ) :
    F.massOn (F.confine D w) univ f = F.massOn w D f := by
  unfold massOn
  refine (sum_subset (F.bags_mono (subset_univ D)) ?_).symm.trans ?_
  · intro A ha hn
    obtain ⟨hp,hb⟩ := F.mem_bags.mp ha
    have he : ¬∀ p ∈ A, F.supp p ⊆ D := fun he => hn (F.mem_bags.mpr
      ⟨fun p h => F.mem_objects.mpr ⟨he p h,(F.mem_objects.mp (hp h)).2⟩,hb⟩)
    push Not at he
    obtain ⟨p,hp,hp'⟩ := he
    rw [prod_eq_zero hp (show F.confine D w p = 0 from ite_eq_right hp'),zero_mul]
  refine sum_congr rfl fun A ha => congrArg (· * f A) (prod_congr rfl fun p hp => ?_)
  exact ite_eq_left (F.mem_objects.mp ((F.mem_bags.mp ha).1 hp)).1

theorem confine_Z (D : Finset V) (w : Ω → ℝ) :
    F.partition (F.confine D w) univ = F.partition w D := by
  simpa only [massOn_const,mul_one] using F.confine_integral D w (fun _ => 1)

theorem confine_mean (D : Finset V) (w : Ω → ℝ) (f : Finset Ω → ℝ) :
    F.localMean (F.confine D w) univ f = F.localMean w D f := by
  rw [localMean,localMean,F.confine_Z,F.confine_integral]

end Mott.Catalogue

