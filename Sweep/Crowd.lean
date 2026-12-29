module

public import Sweep.Homogeneous
public import Sweep.SquareLoad
public import Sweep.ArcProbability

/-! # Local packing of particle labels controlled by the square occupation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512

open BoxGrid Atlas
variable {L H p J : ℕ} [NeZero L] {ℓ : Layout H}

def seatsAt (u : Occ (Site L) p) (s : Site L) := univ.filter fun i => place u i = s

omit [NeZero L] in
theorem seats_count (u : Occ (Site L) p) (s : Site L) : (seatsAt u s).card = number u s := by
  conv_rhs => rw [← occupation_place u]
  simpa [seatsAt,number,occupation] using (Fintype.card_subtype (fun i => place u i = s)).symm

omit [NeZero L] in
theorem seats_sum (u : Occ (Site L) p) (f : Fin p → ℝ) :
    ∑ s, ∑ i ∈ seatsAt u s, f i = ∑ i, f i := sum_fiberwise _ (place u) f

def district (L R : ℕ) [NeZero L] (s : Site L) :=
  univ.filter fun y : Site L => Near R (coords s) (coords y)

def crowd (u : Occ (Site L) p) (R : ℕ) (s : Site L) : ℕ :=
  ∑ a ∈ district L R s, number u a

theorem crowd_eq (u : Occ (Site L) p) (R : ℕ) (s : Site L) :
    crowd u R s = (univ.filter fun i => Near R (coords s) (coords (place u i))).card := by
  simp_rw [crowd,← seats_count]
  rw [← card_biUnion]
  · apply congrArg card
    ext i
    simp only [mem_biUnion,district,seatsAt,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨a,h,he⟩ => he.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩
  intro x _ y _ hn
  exact disjoint_left.mpr fun _ hx hy => hn ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

theorem district_bound (R : ℕ) (s : Site L) :
    (district L R s).card ≤ (2*R+1)^3 := by
  refine le_trans ?_ (ball_card R (coords s))
  refine card_le_card_of_injOn coords (fun x hx => mem_ball.mpr (mem_filter.mp hx).2) ?_
  intro x _ y _ he
  simpa using congrArg (wrap L) he

theorem district_flip (R : ℕ) (f : Site L → ℝ) :
    ∑ x, ∑ y ∈ district L R x, f y = ∑ x, ∑ _ ∈ district L R x, f x := by
  unfold district
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  exact if_congr (Iff.intro Near.symm Near.symm) rfl rfl

theorem crowd_bound (u : Occ (Site L) p) (R : ℕ) :
    ∑ x, (number u x:ℝ) * crowd u R x ≤
      ((↑((2*R+1)^3:ℕ)):ℝ) * ∑ x, (number u x:ℝ)^2 := by
  let f := fun x => (number u x:ℝ)^2
  have hc : ∑ x, ∑ _ ∈ district L R x, f x ≤
      ((↑((2*R+1)^3:ℕ)):ℝ) * ∑ x, f x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (district_bound R x)) (sq_nonneg _)
  have hh : 2 * (∑ x, (number u x:ℝ) * crowd u R x) ≤
      ∑ x, ∑ y ∈ district L R x, (f x+f y) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [crowd,Nat.cast_sum,mul_sum,mul_sum]
    exact sum_le_sum fun y _ => by unfold f; nlinarith only [sq_nonneg ((number u x:ℝ) - number u y)]
  simp_rw [sum_add_distrib] at hh
  rw [district_flip] at hh
  change _ ≤ ((↑((2*R+1)^3:ℕ)):ℝ) * ∑ x, f x
  linarith only [hh,hc]

end Mott.Marked

