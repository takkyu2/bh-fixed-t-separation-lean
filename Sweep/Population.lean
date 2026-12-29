module

public import Sweep.Activity
public import Mott.Decompose

/-! # Exact particle accounting on a projected component -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable [NeZero K] {z p₁ p₂ : Film S K n m} {G : Vicinity S}

theorem unique_piece (rz : Routed G z) (hp : p₁ ∈ pieces G z) (hq : p₂ ∈ pieces G z)
    {a : Cell S m} (ha : a ∈ support p₁) (hb : a ∈ support p₂) : p₁ = p₂ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_pieces rz).mp hp
  obtain ⟨h₅,h₆,h₇,h₈⟩ := (mem_pieces rz).mp hq
  have he := ((G.cylinder m).comp_unique h₁ h₂ h₃ ha).symm.trans
    ((G.cylinder m).comp_unique h₅ h₆ h₇ hb)
  rw [he] at h₄
  exact h₄.symm.trans h₈

theorem outside {y : S} (h : (0,y) ∉ support z) : initial z y = 1 :=
  (vacant_unit h).1

theorem delta_at (rz : Routed G z) (x y : S) (hy : y ∈ region space (pieces G z) x) :
    ∑ u ∈ component space (pieces G z) x, ((initial u y:ℝ) - 1) = (initial z y:ℝ) - 1 := by
  by_cases ha : (0,y) ∈ support z
  · rw [← cover_pieces rz] at ha
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp ha
    have hmem : u ∈ component space (pieces G z) x :=
      mem_filter.mpr ⟨hu,y,hy,mem_space.mpr ⟨0,h⟩⟩
    rw [sum_eq_single_of_mem u hmem]
    · have he := congrArg (fun p => initial p y) ((mem_pieces rz).mp hu).2.2.2
      change initial (restrictTo _ z) y = initial u y at he
      rw [← he,initial,beginTape,restrictTo,splice_input,ite_eq_left h]
      rfl
    intro v hv he
    have hn : (0,y) ∉ support v := fun a => he (unique_piece rz (component_sub hv) hu a h)
    rw [outside hn,Nat.cast_one,sub_self]
  rw [outside ha,Nat.cast_one,sub_self]
  refine sum_eq_zero fun u hu => ?_
  rw [outside (fun a => ha (((mem_pieces rz).mp (component_sub hu)).1 a)),Nat.cast_one,
    sub_self]

theorem delta_piece {x : S} (hu : p₁ ∈ component space (pieces G z) x) :
    ∑ y ∈ region space (pieces G z) x, ((initial p₁ y:ℝ) - 1) = (excess p₁:ℝ) := by
  have he : (excess p₁:ℝ) = ∑ y, ((initial p₁ y:ℝ) - 1) := by
    simp [excess,sum_sub_distrib]
  rw [he]
  refine sum_subset (subset_univ _) fun y _ h => ?_
  have hn : (0,y) ∉ support p₁ := fun ha => h (sub_region hu (mem_space.mpr ⟨0,ha⟩))
  rw [outside hn,Nat.cast_one,sub_self]

theorem component_population (rz : Routed G z) (x : S) :
    ∑ y ∈ region space (pieces G z) x, (initial z y:ℝ) =
      (region space (pieces G z) x).card +
        ∑ u ∈ component space (pieces G z) x, (excess u:ℝ) := by
  have he := sum_congr (s₁ := region space (pieces G z) x) rfl (fun y hy => delta_at rz x y hy)
  rw [sum_comm, sum_sub_distrib, sum_const, nsmul_eq_mul,mul_one] at he
  rw [← sum_congr rfl (fun u hu => delta_piece (z := z) (G := G) (x := x) (p₁ := u) hu)]
  linarith only [he]

theorem component_bound (rz : Routed G z) (x : S) :
    ∑ y ∈ region space (pieces G z) x, (initial z y:ℝ) ≤
      1 + 2 * ∑ u ∈ component space (pieces G z) x, cost u := by
  rw [component_population rz x]
  have h := region_card space x (pieces G z)
  have hl := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sum] at hl
  simp only [cost,← sum_div,sum_add_distrib]
  linarith only [hl]

end Mott.Short
