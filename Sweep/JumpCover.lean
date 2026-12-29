module

public import Sweep.Confinement
public import Winding.Section
public import Mott.Schedule

/-! # An injection of moving ports into their own spatial component -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable {z : Film S K n m} {G : Vicinity S} {hp : p ≤ K}
  (D : Chart hp z) {π : Reel p n m}

open Wind
def rank (a : Port p n m) := (frame (D.profile a.1) a.2).2.val

theorem found {s : Port p n m} {r : Row (S) K}
    (h : atTime z s.1 (D.site s) = r) :
    ∃ hi : rank D s < r.1.val, D.dest s = r.2 ⟨rank D s,hi⟩ := by
  subst r
  obtain ⟨t,a⟩ := s
  unfold atTime
  rw [← D.showDraw t]
  let e := frame (D.profile t)
  refine ⟨(e a).2.isLt,?_⟩
  change D.dest (t,a) = D.dest (t,e.symm (e a))
  rw [e.symm_apply_apply]

theorem rank_unique {s v : Port p n m} (ht : s.1 = v.1)
    (hs : D.site s = D.site v) (hi : rank D s = rank D v) : s = v := by
  obtain ⟨t,i⟩ := s
  obtain ⟨u,j⟩ := v
  dsimp only at ht; subst u
  obtain ⟨⟨x,a⟩,rfl⟩ := (frame (D.profile t)).symm.surjective i
  obtain ⟨⟨y,b⟩,rfl⟩ := (frame (D.profile t)).symm.surjective j
  simp only [Chart.site,place,rank,(frame (D.profile t)).apply_symm_apply] at hs hi
  subst y
  rw [(frame (D.profile t)).apply_symm_apply ⟨x,a⟩,
    (frame (D.profile t)).apply_symm_apply ⟨x,b⟩] at hi
  rw [show a = b from Fin.ext hi]


def code (a : Port p n m) : Jump S n m := (a.1,D.site a,rank D a,D.dest a)

theorem code_inj : Function.Injective (code D) := by
  intro a b h
  simp only [code,Prod.mk.injEq] at h
  exact rank_unique D h.1 h.2.1 h.2.2.1

theorem code_in (a : Port p n m) {u : Film S K n m} (ha : D.dest a ≠ D.site a)
    (hs : atTime z a.1 (D.site a) = atTime u a.1 (D.site a)) :
    code D a ∈ schedule u := by
  obtain ⟨hi,he⟩ := found D hs
  exact mem_schedule.mpr ⟨ha,hi,he.symm⟩

variable [NeZero K]

theorem piece_code (rz : Routed G z) {x : S} (a : Port p n m)
    (ha : D.dest a ≠ D.site a) (hy : D.site a ∈ region space (pieces G z) x) :
    ∃ u ∈ component space (pieces G z) x, code D a ∈ schedule u := by
  obtain ⟨k,hk⟩ := located D a
  have h := (hop_active (show (z a.1.1 a.1.2 (D.site a)).2 k ≠ D.site a by rwa [← hk])).1
  rw [← cover_pieces rz] at h
  obtain ⟨u,hu,hs⟩ := mem_biUnion.mp h
  refine ⟨u,mem_filter.mpr ⟨hu,D.site a,hy,mem_space.mpr ⟨_,hs⟩⟩,code_in D _ ha ?_⟩
  have he := congrArg (fun q => atTime q a.1 (D.site a)) ((mem_pieces rz).mp hu).2.2.2
  refine Eq.trans ?_ he
  exact (splice_in hs a.1.2).symm

def steps (D : Chart hp z) (A : Finset (Port p n m)) :=
  A.filter (fun a => D.dest a ≠ D.site a)

theorem step_count (rz : Routed G z) (h : D.Follows π) (a : Port p n m) :
    (steps D (loop (dial π) a)).card ≤
      ∑ u ∈ component space (pieces G z) (D.site a), (moving u).card := by
  let A := steps D (loop (dial π) a)
  let B := component space (pieces G z) (D.site a)
  have hs : A.image (code D) ⊆ B.biUnion schedule := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    refine mem_biUnion.mpr (piece_code D rz b h₂ ?_)
    exact follow (A := fun v => D.site v ∈ region space (pieces G z) (D.site a))
      mem_region (mem_loop.mp h₁) (step_inside D rz h _)
  rw [← card_image_of_injective _ (code_inj D)]
  exact (card_le_card hs).trans (card_biUnion_le.trans (by simp [B]))

omit [NeZero K] in
theorem has_root {α : Type} [Fintype α] {f : Perm α} {A : Finset α} (h : A ∈ loops f) :
    ∃ a, loop f a = A := by
  obtain ⟨a,_,he⟩ := mem_image.mp h
  exact ⟨a,he⟩

omit [NeZero K] in
theorem loops_card (π : Reel p n m) : (loops (dial π)).card ≤ p := by
  let f := fun a => loop (dial π) (sectionAt (0,0) a)
  have h : loops (dial π) ⊆ univ.image f := by
    intro A hA
    obtain ⟨⟨t,a⟩,rfl⟩ := has_root hA
    obtain ⟨b,rfl⟩ := (offsetPerm π t).surjective a
    exact mem_image.mpr ⟨b,mem_univ _,loop_eq (mark_same π t b)⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

end Mott.Short
