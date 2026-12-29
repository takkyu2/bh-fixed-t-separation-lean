module

public import Sweep.ColdSelf
public import Sweep.BondHistory

/-! # A fourth-moment estimate for all hops, without summing paths in a spatial component -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512


variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w : Ω → ℝ} (Q : Ω → ℤ) {D : Finset V} {A : Finset Ω}

theorem bag_size (ha : A ∈ F.bags D) : A.card ≤ D.card := by
  have hs (p : ↥A) := F.mem_objects.mp ((F.mem_bags.mp ha).1 p.property)
  let f : ↥A → ↥D := fun p => ⟨(hs p).2.1.choose,(hs p).1 (hs p).2.1.choose_spec⟩
  have hi : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    by_contra hn
    have hu := (F.mem_bags.mp ha).2 _ p.property _ q.property hn
    have hv : (f p).val ∈ F.supp q.val := by rw [he]; exact (hs q).2.1.choose_spec
    exact disjoint_left.mp hu (F.graph.subset_near _ (hs p).2.1.choose_spec) hv
  simpa using Fintype.card_le_of_injective _ hi

theorem sum_fixed {C : ℝ} (hw : ∀ z, 0 ≤ w z)
    (h : ∀ q, F.coeff w Q D q ≤ C * F.coeff w Q D 0)
    {f : Ω → ℝ} (hf : ∀ z, 0 ≤ f z) :
    F.massOn w D (fun A => (∑ z ∈ A, f z) * flag (charge Q A = 0)) ≤
      (C * F.coeff w Q D 0) * ∑ z ∈ F.objects D, w z * f z := by
  calc
    _ = ∑ z ∈ F.objects D,
        F.massOn w D (fun A => flag ({z} ⊆ A) * flag (charge Q A = 0)) * f z := by
      simp only [massOn]
      simp only [sum_mul (s := F.bags D)]
      rw [sum_comm (s := F.objects D)]
      refine sum_congr rfl fun B hb => ?_
      rw [sum_mul,mul_sum]
      symm
      refine Eq.trans (sum_subset (F.mem_bags.mp hb).1 ?_).symm ?_
      · intro z _ hz; simp [flag,hz]
      refine sum_congr rfl fun z hz => ?_
      simp only [flag_one (singleton_subset_iff.mpr hz),one_mul]; ring
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      have he := F.fixed_inclusion Q D {z} hw h
      rw [prod_singleton] at he
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (hf z)

end Mott.Catalogue
