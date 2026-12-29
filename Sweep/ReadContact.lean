module

public import Sweep.ReadSites

/-! # Detection of both inputs to each registered exchange from the common data -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  {B : Book τ L K n m p d} {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent

variable {M p' : ℕ} {C : Book τ M K n m p' d}
  {w : Port p' n m} {ξ : Noise L K n m} {η : Noise M K n m}

open Spatial
variable {u : Site L} {v' : Site M}
  {S : Site L → Site M → Prop} {l r : ℕ}

open Patch Tags
variable [NeZero L] [NeZero M] {R : ℕ}
  {hl : width R ≤ L} {hm : width R ≤ M}
  {x' y' : Site M}

variable [NeZero p] [NeZero p']


omit [NeZero L] in
theorem rank_left (i : B.Mark) : B.rank (B.left i) = 0 := by
  have he := B.rank_capacity (B.left i)
  rw [B.left_time,B.left_site,B.launch_one i (.inl rfl)] at he
  omega

omit [NeZero L] in
theorem rank_right (i : B.Mark) : B.rank (B.right i) = 0 := by
  have he := B.rank_capacity (B.right i)
  rw [B.right_time,B.right_site,B.launch_one i (.inr rfl)] at he
  omega

omit [NeZero L] [NeZero M] [NeZero p] [NeZero p'] in
theorem record_gate (h : B.recordAt hl u ξ = C.recordAt hm v' η)
    (e : street hl hm u v' x x') (f : street hl hm u v' y y') (t : Stamp n m) :
    GateAt B.two B.cal B.bag t x y ↔ GateAt C.two C.cal C.bag t x' y' := by
  obtain ⟨a,rfl,rfl⟩ := e
  obtain ⟨b,rfl,rfl⟩ := f
  exact iff_of_eq (congrArg (fun q => q.gates t a b) h)

theorem record_mark (h : B.recordAt hl u ξ = C.recordAt hm v' η) (i : B.Mark)
    (hi : separation u (B.chart.site (B.left i)) < R ∨
      separation u (B.chart.site (B.right i)) < R) :
    ∃ j, B.Coupled C (street hl hm u v') (B.left i) (C.left j) ∧
      B.Coupled C (street hl hm u v') (B.right i) (C.right j) := by
  have ht := left_near_right i u
  rw [B.left_site,B.right_site] at hi ht
  obtain ⟨x,hx⟩ := street_at hl hm v' (show separation u (B.path i).x ≤ R by omega)
  obtain ⟨y,hy⟩ := street_at hl hm v' (show separation u (B.path i).y ≤ R by omega)
  have hg := (record_gate h hx hy _).mp (gate_piece B i)
  have he : y ∈ (cubicGraph M).hood x :=
    street_hood hx hy (cubicGraph_edge i.val.2.1)
  obtain ⟨j,hj,h₁,h₂⟩ := of_gate C hg he (mt (street_pair hy hx).mpr (B.valid i).diff.symm)
  refine ⟨j,?_,?_⟩
  · exact ⟨hj.symm, by rw [B.left_site,C.left_site,h₁]; exact hx,
      (rank_left i).trans (rank_left j).symm⟩
  exact ⟨hj.symm, by rw [B.right_site,C.right_site,h₂]; exact hy,
    (rank_right i).trans (rank_right j).symm⟩

end Mott.Book
