module

public import Sweep.Population
public import Mott.Chart
public import Mott.Arcs

/-! # Actual wire orbits stay within a projected component -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable [NeZero K] {z : Film S K n m} {G : Vicinity S} {hp : p ≤ K}
  (D : Chart hp z) {π : Reel p n m}

omit [NeZero K] in
theorem located (a : Port p n m) :
    ∃ i, D.dest a = (z a.1.1 a.1.2 (D.site a)).2 i := by
  obtain ⟨t,a⟩ := a
  change ∃ i, D.dest (t,a) = (z t.1 t.2 (D.site (t,a))).2 i
  rw [← D.showDraw t]
  let e := frame (D.profile t)
  refine ⟨(e a).2,?_⟩
  change D.dest (t,a) = D.dest (t,e.symm (e a))
  rw [e.symm_apply_apply]

theorem step_inside (rz : Routed G z) (h : D.Follows π) (x : S) (a : Port p n m)
    (ha : D.site a ∈ region space (pieces G z) x) :
    D.site (dial π a) ∈ region space (pieces G z) x := by
  obtain ⟨k,hk⟩ := located D a
  rw [h,hk]
  by_cases e : (z a.1.1 a.1.2 (D.site a)).2 k = D.site a
  · rwa [e]
  obtain ⟨h₁,h₂⟩ := hop_active e
  rw [← cover_pieces rz] at h₁
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp h₁
  have hs := ((mem_pieces rz).mp hu).2.2.1
  have ht := hs _ he _ h₂ (G.spatial (rz _ _ _ k) _)
  exact closed_region u hu _ ha (mem_space.mpr ⟨_,he⟩) (mem_space.mpr ⟨_,ht⟩)

def home (a : Fin p) := D.site (sectionAt (0,0) a)

theorem in_region (rz : Routed G z) (h : D.Follows π) {a b : Fin p}
    (hab : b ∈ orbit (turn π) a) :
    home D b ∈ region space (pieces G z) (home D a) := by
  have ht := (dial_section π a b).mpr (mem_filter.mp hab).2
  exact follow (A := fun u => D.site u ∈ region space (pieces G z) (home D a)) mem_region
    ht (step_inside D rz h _)

omit [NeZero K] in
theorem home_sum (f : S → ℝ) :
    ∑ a, f (home D a) = ∑ x, (initial z x:ℝ) * f x := by
  have he (x : S) : initial z x = ∑ i, if home D i = x then 1 else 0 := by
    change input (z (0,0).1 (0,0).2) x = _
    rw [D.source (0,0)]
    have hh := number_eq_sum (fun i => D.site ((0,0),i)) x
    rw [D.profile_eq] at hh
    exact hh
  simp_rw [he,Nat.cast_sum,sum_mul]
  rw [sum_comm (s := (univ : Finset S))]
  exact sum_congr rfl fun i _ => by simp

theorem orbit_inside (rz : Routed G z) (h : D.Follows π) (a : Fin p) :
    ((orbit (turn π) a).card:ℝ) ≤
      ∑ x ∈ region space (pieces G z) (home D a), (initial z x:ℝ) := by
  let R := region space (pieces G z) (home D a)
  have he := home_sum D (fun x => if x ∈ R then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at he
  rw [show univ.filter (fun y => y ∈ R) = R by ext; simp] at he
  refine le_trans ?_ he.le
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card fun b hb => mem_filter.mpr
    ⟨mem_univ _,in_region D rz h hb⟩)

end Mott.Short
