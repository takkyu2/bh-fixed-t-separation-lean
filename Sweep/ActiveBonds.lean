module

public import Mott.Threads
public import Sweep.BondHistory
public import Sweep.Confinement

/-! # Exact conditional law of the spatially active two-hop pieces -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


open Sweep
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Ω]

def heads (b : ι → Ω) (c : Toss ι) :=
  (univ.filter (fun i => c i = true)).image b

omit [DecidableEq ι] in
theorem heads_mem {b : ι → Ω} (hb : Function.Injective b) (c : Toss ι) (i : ι) :
    b i ∈ heads b c ↔ c i = true := by
  simp [heads,hb.eq_iff]

theorem heads_law {b : ι → Ω} (hb : Function.Injective b) (f : Finset Ω → ℝ) :
    (fair ι).law.eval (fun c => f (heads b c)) = Bits.avg Bits.fair (univ.image b) f := by
  refine sum_bij (fun c _ => heads b c) (fun c _ =>
    mem_powerset.mpr (image_mono b (filter_subset _ _))) ?_ ?_ ?_
  · intro c _ c' _ he
    funext i
    have hi := heads_mem hb c i
    rw [he,heads_mem hb c'] at hi
    exact Bool.eq_iff_iff.mpr hi.symm
  · intro A hA
    refine ⟨fun i => decide (b i ∈ A),mem_univ _,?_⟩
    ext y
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact of_decide_eq_true (mem_filter.mp hi).2
    intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_powerset.mp hA h)
    exact (heads_mem hb _ i).mpr (decide_eq_true h)
  intro c _
  dsimp only
  congr 1
  unfold Bits.mass
  rw [prod_image hb.injOn]
  norm_num [Coins.law,fair,Bits.fair]

namespace Book
variable {τ : Type} [Fintype τ] [DecidableEq τ] {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d)

omit [DecidableEq τ] in
theorem pieces_pool : univ.image B.piece = B.bag ∩ Short.pool B.cal B.two n L := by
  ext z
  rw [mem_image,mem_inter,Short.pool,mem_launches]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨B.in_bag i,_,B.cal.mem_layers.mpr ⟨i.val.1,rfl⟩,i.val.2.1,mem_univ _,i.val.2.2,rfl⟩
  rintro ⟨hz,j,hj,e,_,u,rfl⟩
  obtain ⟨a,rfl⟩ := B.cal.mem_layers.mp hj
  exact ⟨⟨(a,e,u),hz⟩,mem_univ _,rfl⟩

def debris := B.bag \ Short.pool B.cal B.two n L

def bonds (c : Toss B.Mark) := (heads B.piece c).image Short.space

open scoped Fin.CommRing
variable [NeZero L]

def district (c : Toss B.Mark) (x : Site L) :=
  Geo.patch (Geo.hood L) Short.space x B.debris (B.bonds c)

def records (c : Toss B.Mark) (x : Site L) :=
  Geo.found (Geo.hood L) Short.space x B.debris (B.bonds c)

theorem marker_eq (a : ℝ) (x : Site L) (R : ℕ) :
    (fair B.Mark).law.eval (fun c =>
      Geo.marker (Geo.hood L) Short.space (fun z => a*(excess z:ℝ)) x R B.debris (B.bonds c)) =
    Neutral.weigh (Geo.hood L) Short.space (fun z => a*(excess z:ℝ)) x R
      (Short.pool B.cal B.two n L) B.bag := by
  unfold bonds
  rw [heads_law B.injective (fun A =>
    Geo.marker (Geo.hood L) Short.space (fun z => a*(excess z:ℝ)) x R B.debris (A.image Short.space)),
    B.pieces_pool]
  rfl

end Book
end Mott
