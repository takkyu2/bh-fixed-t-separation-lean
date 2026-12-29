module

public import Sweep.PatchEmbed

/-! # Conservation, closure, and exact grand weight of an embedded film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  {K n m : ℕ} [NeZero K] (e : S ↪ T)
  {z : Film S K n m} {u : Film T K n m} {D : Finset S}
  {A : Matrix S S ℝ} {B : Matrix T T ℝ} {x : S} {y : T}

def sheet (m : ℕ) (D : Finset S) : Finset (Cell S m) := univ ×ˢ D

theorem join_layer (d d' : Draw S K) :
    arrive (layer e d) = input (layer e d') ↔ arrive d = input d' := by
  constructor
  · intro h; funext x; simpa using congrFun h (e x)
  intro h
  funext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x,rfl⟩ := hy
    rw [arrive_eq,input_eq,h]
  rw [arrive_away e _ hy,input_away e _ hy]

theorem closed_fill (z : Film S K n m) : Closed (fill e z) ↔ Closed z := by
  simp only [Closed,Valid,Matched,Linked,beginTape,endTape,finalCount,initial,fill,join_layer]

theorem draw_price (ha : ∀ x, A x x = 0) (hb : ∀ y, B y y = 0)
    (hr : ∀ x ∈ D, ∀ y ∈ D, B (e x) (e y) = A x y)
    (hz : support z ⊆ sheet m D) (h t : ℝ) (j i) :
    drawWeight B h t (fill e z j i) = drawWeight A h t (z j i) := by
  symm
  refine Fintype.prod_of_injective e e.injective _ _ (fun y hy => ?_) (fun x => ?_)
  · rw [fill,layer_away e _ hy]
    simp [rowWeight,idle,leg,hb]
  rw [fill,layer_at]
  unfold rowWeight
  refine congrArg (Real.exp _ * ·) (prod_congr rfl fun a _ => ?_)
  change leg A t x ((z j i x).2 a) = leg B t (e x) (e ((z j i x).2 a))
  by_cases h₀ : (z j i x).2 a = x
  · simp [h₀,leg,ha,hb]
  obtain ⟨hx,hy⟩ := hop_active h₀
  have hm := hr _ (mem_product.mp (hz hx)).2 _ (mem_product.mp (hz hy)).2
  simp [leg,hm,Ne.symm h₀]

theorem price (ha : ∀ x, A x x = 0) (hb : ∀ y, B y y = 0)
    (hr : ∀ x ∈ D, ∀ y ∈ D, B (e x) (e y) = A x y)
    (hz : support z ⊆ sheet m D) (h t : ℝ) :
    closedW B h t (fill e z) = closedW A h t z := by
  by_cases hc : Closed z
  · rw [closedW_eq ((closed_fill e _).2 hc),closedW_eq hc]
    exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => draw_price e ha hb hr hz h t j i
  exact (not_ne_iff.mp (fun hn => hc ((closed_fill e _).1 (closed_of_ne hn)))).trans
    (not_ne_iff.mp (fun hn => hc (closed_of_ne hn))).symm

end Mott.Patch

