module

public import Mott.Coefficient

/-! # Embedding an arbitrary finite film with one stationary particle on each unused site -/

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

def row {U V : Type} (f : U → V) (z : Row U K) : Row V K :=
  ⟨z.1,f ∘ z.2⟩

def layer (d : Draw S K) : Draw T K :=
  Function.extend e (fun x => row e (d x)) idle

def fill (z : Film S K n m) : Film T K n m := fun j i => layer e (z j i)

def cell (m : ℕ) : Cell S m ↪ Cell T m :=
  (Function.Embedding.refl _).prodMap e

omit [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
@[simp] theorem cell_apply (j : Fin (m+1)) (x : S) : cell e m (j,x) = (j,e x) := rfl

omit [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
@[simp] theorem layer_at (d : Draw S K) (x : S) : layer e d (e x) = row e (d x) :=
  e.injective.extend_apply _ _ _

omit [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem layer_away (d : Draw S K) (hy : y ∉ Set.range e) : layer e d y = idle y :=
  Function.extend_apply' _ _ y hy

omit [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
@[simp] theorem input_eq (d : Draw S K) (x : S) : input (layer e d) (e x) = input d x := by
  rw [input,layer_at]; rfl

omit [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem input_away (d : Draw S K) (hy : y ∉ Set.range e) : input (layer e d) y = 1 := by
  rw [input,layer_away e _ hy]; rfl

omit [Fintype S] [Fintype T] [NeZero K] in
@[simp] theorem row_send (p : Row S K) (x : S) : send (row e p) (e x) = send p x := by
  unfold send
  apply sum_congr rfl
  intro i _
  change (if e (p.2 i) = e x then 1 else 0 : ℕ) = _
  by_cases h : p.2 i = x <;> simp [h]

omit [Fintype T] in
theorem idle_send {a b : T} (h : a ≠ b) : send (idle (K := K) a) b = 0 :=
  (send_zero _ _).mpr fun _ => h

omit [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem away_ne (hy : y ∉ Set.range e) (x : S) : y ≠ e x :=
  fun h => hy ⟨x,h.symm⟩

@[simp] theorem arrive_eq (d : Draw S K) (x : S) : arrive (layer e d) (e x) = arrive d x := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun y hy => ?_) (fun b => ?_)
  · rw [layer_away e _ hy]
    exact idle_send (away_ne e hy x)
  rw [layer_at,row_send]

@[simp] theorem inward_eq (d : Draw S K) (x : S) : inward (e x) (layer e d) = inward x d := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun y hy => ?_) (fun b => ?_)
  · rw [layer_away e _ hy]
    simp [idle_send (away_ne e hy x)]
  simp only [layer_at, row_send,EmbeddingLike.apply_eq_iff_eq]

omit [DecidableEq S] in
theorem inward_away (d : Draw S K) (hy : y ∉ Set.range e) : inward y (layer e d) = 0 := by
  refine (inward_zero _ _).mpr fun b hb => ?_
  by_cases he : b ∈ Set.range e
  · obtain ⟨a,rfl⟩ := he
    rw [layer_at,send_zero]
    exact fun j => (away_ne e hy ((d a).2 j)).symm
  rw [layer_away e _ he]; exact idle_send hb

end Mott.Patch

