module

public import Sweep.Forest
public import Sweep.Deletion

/-! # A canonical exponential moment for projected connected components -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Cluster
set_option synthInstance.maxSize 512

variable {S Ω : Type} [DecidableEq S] [DecidableEq Ω]
  {X : Ω → Finset S} {A B D : Finset Ω} {R T : Finset S} {z : Ω} {x : S}


open Mott
variable {V : Type} [DecidableEq V] [Fintype Ω] [Fintype S]
  {C : ℝ} {w : Ω → ℝ}

def marker (X : Ω → Finset S) (d : Ω → ℝ) (x : S) (A : Finset Ω) :=
  Real.exp (∑ z ∈ component X A x, d z)

omit [DecidableEq Ω] [DecidableEq S] [Fintype Ω] [Fintype S] in
theorem term_pos (hw : ∀ z, 0 ≤ w z) (X : Ω → Finset S) (R : Finset S) (A : Finset Ω) :
    0 ≤ term X w R A := by
  unfold term
  split
  · exact prod_nonneg fun _ _ => hw _
  · exact le_rfl

omit [Fintype Ω] [DecidableEq Ω] in
theorem marker_le (X : Ω → Finset S) (d : Ω → ℝ) (x : S) (h : A ⊆ D) :
    marker X d x A ≤ ∑ B ∈ D.powerset,
      term X (fun z => Real.exp (d z)) {x} B * flag (B ⊆ A) := by
  have he : component X A x ∈ D.powerset := mem_powerset.mpr (component_sub.trans h)
  refine le_trans ?_ (single_le_sum (f := fun B =>
    term X (fun z => Real.exp (d z)) {x} B * flag (B ⊆ A))
    (fun _ _ => mul_nonneg (term_pos (fun _ => (Real.exp_pos _).le) _ _ _) (flag_nonneg _)) he)
  rw [term,ite_eq_left (component_attached X x A),flag_one component_sub,mul_one,
    marker,Real.exp_sum]

theorem canonical_moment (F : Catalogue V Ω) (Q : Ω → ℤ) (E : Finset V)
    (hw : ∀ z, 0 ≤ w z) (hc : 0 ≤ C)
    (h : ∀ q, F.coeff w Q E q ≤ C * F.coeff w Q E 0)
    (d : Ω → ℝ) (x : S)
    (hf : ∀ y, fee X (fun z => w z * Real.exp (d z)) (F.objects E) y ≤ 1/2) :
    F.massOn w E (fun A => marker X d x A * flag (Catalogue.charge Q A = 0)) ≤
      (C * Real.exp (1/2)) * F.coeff w Q E 0 := by
  let p := fun B => term X (fun z => Real.exp (d z)) {x} B
  have hp (B : Finset Ω) : 0 ≤ p B := term_pos (fun _ => (Real.exp_pos _).le) _ _ _
  let W := fun z => w z * Real.exp (d z)
  let K := C * F.coeff w Q E 0
  have hk : 0 ≤ K := mul_nonneg hc (F.coeff_nonneg hw _ _ _)
  calc
    _ ≤ ∑ A ∈ F.bags E, ∑ B ∈ (F.objects E).powerset,
        p B * ((∏ z ∈ A, w z) * (flag (B ⊆ A) * flag (Catalogue.charge Q A = 0))) := by
      refine sum_le_sum fun A ha => ?_
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (marker_le X d x (F.mem_bags.mp ha).1) (flag_nonneg _))
        (prod_nonneg fun _ _ => hw _)) ?_
      rw [sum_mul,mul_sum]
      exact sum_le_sum fun _ _ => le_of_eq (by unfold p; ring)
    _ ≤ K * forest X W {x} (F.objects E) := by
      rw [sum_comm,forest,mul_sum]
      refine sum_le_sum fun B _ => ?_
      rw [← mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left (F.fixed_inclusion Q E B hw h) (hp B)) ?_
      change p B * (K * ∏ z ∈ B, w z) ≤ _
      unfold p term W
      split
      · rw [prod_mul_distrib]; exact le_of_eq (by ring)
      · simp
    _ ≤ K * Real.exp (1/2) := mul_le_mul_of_nonneg_left
        (root_le (fun _ => mul_nonneg (hw _) (Real.exp_pos _).le) _ hf _) hk
    _ = _ := by unfold K; ring

end Sweep.Cluster
