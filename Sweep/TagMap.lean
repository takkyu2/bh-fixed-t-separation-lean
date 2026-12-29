module

public import Sweep.TraceMap
public import Sweep.TagLocal

/-! # Embedding the local background and the marked interaction energy -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  {K n m k : ℕ} [NeZero K] (e : S ↪ T)

def liftTags (k : ℕ) : Config S k ↪ Config T k :=
  ⟨fun a => e ∘ a,fun _ _ h => funext fun i => e.injective (congrFun h i)⟩

omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] in
@[simp] theorem lift_at (a : Config S k) (i : Fin k) :
    liftTags e k a i = e (a i) := rfl

theorem loads_map [Nonempty S] (A : Finset (Film S K n m)) (j i x) :
    loads (A.map (Patch.embed e K n m)) j i (e x) = loads A j i x := by
  rw [loads,loads,prod_filter,prod_filter,prod_map]
  refine prod_congr rfl fun p _ => ?_
  change (if (j,e x) ∈ support (Patch.fill e p) then input (Patch.fill e p j i) (e x) else 1) = _
  rw [Patch.support_fill,← Patch.cell_apply]
  simp only [Finset.mem_map',Patch.fill,Patch.input_eq]

theorem price_map {u : S → ℕ} {v : T → ℕ} (hu : ∀ x, v (e x) = u x)
    (a : Config S k) : price v (liftTags e k a) = price u a := by
  unfold price potential
  rw [← sum_add_distrib,← sum_add_distrib]
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun y hy => ?_) (fun x => ?_)
  · have hz : number (occupation (liftTags e k a)) y = 0 := by
      rw [number_eq_sum]
      exact sum_eq_zero fun i _ => ite_eq_right (fun h => hy ⟨a i,h⟩)
    simp [hz]
  simp only [hu,number_eq_sum,lift_at,e.injective.eq_iff]

theorem diagonal_map {U : LabelKernel S (k+1)} {V : LabelKernel T (k+1)}
    (h : ByMap (liftTags e (k+1)) U V) (x : S) :
    diagonalAt (e x) V = diagonalAt x U := by
  symm
  refine Fintype.sum_of_injective (liftTags e (k+1)) (liftTags e (k+1)).injective _ _
    (fun b hb => ?_) (fun a => ?_)
  · simp [h.miss b hb]
  have he : turn T (k+1) (liftTags e (k+1) a) = liftTags e (k+1) (turn S (k+1) a) := rfl
  simp only [lift_at,e.injective.eq_iff,he,h.hit]

end Mott.Tags

