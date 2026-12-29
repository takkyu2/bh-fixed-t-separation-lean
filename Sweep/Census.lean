module

public import Sweep.Held
public import Sweep.TailBound

/-! # Exact population in a contracted component, including unmatched particles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Book
set_option synthInstance.maxSize 512


open Sweep Short
open scoped Fin.CommRing
variable {τ : Type} {L K n m p d : ℕ} [NeZero K] (B : Book τ L K n m p d)
  {s : Port p n m} {x y : Site L} {t : Stamp n m} {i : B.Mark}
  {π : Reel p n m} {c : Toss B.Mark}


variable [NeZero L] [Fintype τ]
  {u : Film (Site L) K n m}

theorem records_sub (hu : u ∈ B.records c x) : u ∈ B.bag :=
  (mem_sdiff.mp (mem_filter.mp hu).1).1

theorem records_space (hu : u ∈ B.records c x) : space u ⊆ B.district c x := by
  obtain ⟨hu,y,hy,he⟩ := mem_filter.mp hu
  exact Geo.patch_close _ hu y hy he

theorem district_delta (hy : y ∈ B.district c x) :
    ∑ z ∈ B.records c x, ((initial z y:ℝ) - 1) = (initial B.z y:ℝ) - 1 := by
  by_cases ha : (0,y) ∈ support B.z
  · rw [← cover_pieces B.routed] at ha
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp ha
    have hd : u ∈ B.debris :=
      mem_sdiff.mpr ⟨hu,fun hp => pool_blank B.cal B.two B.large hp y h⟩
    have hmem : u ∈ B.records c x := mem_filter.mpr ⟨hd,y,hy,mem_space.mpr ⟨0,h⟩⟩
    rw [sum_eq_single_of_mem u hmem]
    · have he := congrArg (fun p => initial p y) ((mem_pieces B.routed).mp hu).2.2.2
      change initial (restrictTo _ B.z) y = initial u y at he
      rw [← he,initial,beginTape,restrictTo,splice_input,ite_eq_left h]
      rfl
    intro v hv he
    have hn : (0,y) ∉ support v := fun a => he (unique_piece B.routed (B.records_sub hv) hu a h)
    rw [outside hn,Nat.cast_one,sub_self]
  rw [outside ha,Nat.cast_one,sub_self]
  refine sum_eq_zero fun u hu => ?_
  rw [outside (fun a => ha (((mem_pieces B.routed).mp (B.records_sub hu)).1 a)),Nat.cast_one,
    sub_self]

theorem record_delta (hu : u ∈ B.records c x) :
    ∑ y ∈ B.district c x, ((initial u y:ℝ) - 1) = (excess u:ℝ) := by
  rw [excess_cast]
  refine sum_subset (subset_univ _) fun y _ h => ?_
  have hn : (0,y) ∉ support u := fun ha => h (B.records_space hu (mem_space.mpr ⟨0,ha⟩))
  rw [outside hn,Nat.cast_one,sub_self]

theorem inhabitants_eq (c : Toss B.Mark) (x : Site L) :
    B.inhabitants c x = (B.district c x).card + ∑ u ∈ B.records c x, (excess u:ℝ) := by
  have he := sum_congr (s₁ := B.district c x) rfl (fun y hy => B.district_delta hy)
  rw [sum_comm, sum_sub_distrib, sum_const, nsmul_eq_mul,mul_one] at he
  rw [← sum_congr rfl (fun u hu => B.record_delta (c := c) (x := x) (u := u) hu)]
  unfold inhabitants
  linarith only [he]

def census (c : Toss B.Mark) (R : ℕ) (x : Site L) :=
  Geo.marker (Geo.hood L) space (fun z => Geo.toll R*(excess z:ℝ)) x R B.debris (B.bonds c)

theorem census_eq (c : Toss B.Mark) (R : ℕ) (x : Site L) :
    B.census c R x = Real.exp (Geo.toll R * B.inhabitants c x) := by
  rw [B.inhabitants_eq,mul_add,mul_sum]
  rfl

end Mott.Book
