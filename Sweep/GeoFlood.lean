module

public import Sweep.GeoDrift
public import Sweep.Forest

/-! # Reachable sets for a regular graph and selected exceptional hyperedges -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Finset S}
  {x y : S} {n : ℕ} {C D : Finset (Finset S)}

variable {Ω : Type} [DecidableEq Ω] {X : Ω → Finset S}
  {w : Ω → ℝ} {P R T U B : Finset S} {J K H : Finset Ω}

def Stable (A : S → Finset S) (P : Finset S) (C : Finset (Finset S)) (T : Finset S) :=
  ∀ x ∈ T, x ∈ P → ∀ y ∈ P, Joined A C x y → y ∈ T

def flood (A : S → Finset S) (X : Ω → Finset S) (P R : Finset S)
    (K : Finset Ω) (C : Finset (Finset S)) :=
  univ.filter fun x => ∀ T, R ∩ P ⊆ T → Stable A P C T → Closed X K T → x ∈ T

omit [DecidableEq Ω] in
theorem flooded (hr : R ∩ P ⊆ T) (hs : Stable A P C T) (hc : Closed X K T) :
    flood A X P R K C ⊆ T := fun _ h => (mem_filter.mp h).2 _ hr hs hc

omit [DecidableEq Ω] in
theorem seeded (A : S → Finset S) (X : Ω → Finset S) (P R : Finset S)
    (K : Finset Ω) (C : Finset (Finset S)) : R ∩ P ⊆ flood A X P R K C :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,fun _ hr _ _ => hr h⟩

omit [DecidableEq Ω] in
theorem stable_flood : Stable A P C (flood A X P R K C) := by
  intro x hx hp y hy he
  exact mem_filter.mpr ⟨mem_univ _,fun _ hr hs hc =>
    hs x ((mem_filter.mp hx).2 _ hr hs hc) hp y hy he⟩

omit [DecidableEq Ω] in
theorem closed_flood : Closed X K (flood A X P R K C) := by
  intro z hz x hx he y hy
  exact mem_filter.mpr ⟨mem_univ _,fun _ hr hs hc =>
    hc z hz x ((mem_filter.mp hx).2 _ hr hs hc) he hy⟩

omit [DecidableEq Ω] in
theorem flood_in (h : ∀ z ∈ K, X z ⊆ P) : flood A X P R K C ⊆ P :=
  flooded inter_subset_right (fun _ _ _ _ he _ => he) (fun z hz _ _ _ => h z hz)

omit [DecidableEq Ω] in
theorem flood_mono (h : C ⊆ D) : flood A X P R K C ⊆ flood A X P R K D :=
  flooded (seeded _ _ _ _ _ _) (fun x hx hp y hy he =>
    stable_flood x hx hp y hy ⟨he.1,h he.2⟩) closed_flood

def Hits (X : Ω → Finset S) (U : Finset S) (z : Ω) := ∃ x ∈ U, x ∈ X z
def queue (X : Ω → Finset S) (R U B : Finset S) (J : Finset Ω) :=
  ((R \ U) ∪ B) ∪ J.biUnion X

def EdgeBound (A : S → Finset S) (C : Finset (Finset S)) (U B : Finset S) :=
  ∀ x ∈ U, ∀ y, Joined A C x y → y ∈ U ∨ y ∈ B

theorem flood_split (hed : EdgeBound A C U B)
    (hJ : ∀ z ∈ J, X z ⊆ P) (hK : ∀ z ∈ K, ¬ Hits X U z) :
    flood A X P R (J ∪ K) C ⊆
      U ∪ flood A X (P \ U) (queue X R U B J) K C := by
  let Q := queue X R U B J
  let T := flood A X (P \ U) Q K C
  have hq : Q ∩ (P \ U) ⊆ T := seeded _ _ _ _ _ _
  have add (x : S) (hx : x ∈ Q) (hp : x ∈ P) : x ∈ U ∪ T := by
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun he =>
      hq (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hp,he⟩⟩))
  refine flooded ?_ ?_ ?_
  · intro x hx
    obtain ⟨hr,hp⟩ := mem_inter.mp hx
    by_cases hu : x ∈ U
    · exact mem_union_left _ hu
    exact add x (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hr,hu⟩))) hp
  · intro x hx hp y hy he
    by_cases hu : y ∈ U
    · exact mem_union_left _ hu
    by_cases hx' : x ∈ U
    · have hb := (hed _ hx' _ he).resolve_left hu
      exact add _ (mem_union_left _ (mem_union_right _ hb)) hy
    exact mem_union_right _ (stable_flood x ((mem_union.mp hx).resolve_left hx')
      (mem_sdiff.mpr ⟨hp,hx'⟩) y (mem_sdiff.mpr ⟨hy,hu⟩) he)
  · intro z hz x hx he y hy
    rcases mem_union.mp hz with hj|hk
    · exact add _ (mem_union_right _ (mem_biUnion.mpr ⟨z,hj,hy⟩)) (hJ _ hj hy)
    exact mem_union_right _ (closed_flood z hk x ((mem_union.mp hx).resolve_left
      fun h => hK z hk ⟨x,h,he⟩) he hy)

omit [DecidableEq Ω] in
theorem flood_equal (h : ∀ e ∈ (incident U)ᶜ, e ∈ C ↔ e ∈ D) :
    flood A X (P \ U) R K C = flood A X (P \ U) R K D := by
  have he (x y : S) (hx : x ∈ P \ U) (hy : y ∈ P \ U) : ({x,y} : Finset S) ∈ (incident U)ᶜ := by
    refine mem_compl.mpr fun hh => ?_
    obtain ⟨z,hz,hz'⟩ := (mem_filter.mp hh).2
    simp only [mem_insert,mem_singleton] at hz'
    rcases hz' with rfl|rfl
    · exact (mem_sdiff.mp hx).2 hz
    exact (mem_sdiff.mp hy).2 hz
  apply Subset.antisymm
  · exact flooded (seeded _ _ _ _ _ _) (fun x hx hp y hy hj =>
      stable_flood x hx hp y hy ⟨hj.1,(h _ (he _ _ hp hy)).mp hj.2⟩) closed_flood
  exact flooded (seeded _ _ _ _ _ _) (fun x hx hp y hy hj =>
    stable_flood x hx hp y hy ⟨hj.1,(h _ (he _ _ hp hy)).mpr hj.2⟩) closed_flood

end Sweep.Geo
