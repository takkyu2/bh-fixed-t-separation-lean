module

public import Sweep.RouteReach
public import Sweep.TagLocal

/-! # Counting all paths through a fixed neighbourhood in the discrete torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}

open Mott.Patch
variable [NeZero L]

theorem packed_sites (hw : width r ≤ L) (o : Site L) :
    #(Tags.ball o r) ≤ width r ^ 3 := by
  simpa only [sheet,card_product,card_univ,Fintype.card_fin,zero_add,one_mul]
    using Tags.ball_count hw o 0

theorem packed_set (hw : width r ≤ L) (hs : Crowded s Q) (ha : ∀ x ∈ B, separation o (s x) ≤ r) :
    #B ≤ width r ^ 3 * Q := by
  let U := fun z => univ.filter fun x => s x = z
  have hz : B ⊆ (Tags.ball o r).biUnion U :=
    fun x hx => mem_biUnion.mpr ⟨s x,Tags.mem_ball.mpr (ha x hx),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (card_le_card hz).trans ((card_biUnion_le_card_mul _ _ Q ?_).trans
    (Nat.mul_le_mul_right _ (packed_sites hw o)))
  intro z _
  exact (count_site s z).symm.trans_le (hs z)

omit [Fintype α] in
theorem packed_anchor {b : Site L → α} (hw : width r ≤ L)
    (hb : ∀ o, separation o (s (b o)) ≤ r) : Crowded b (width r ^ 3) := by
  intro x
  refine (card_le_card (t := Tags.ball (s x) r) ?_).trans (packed_sites hw _)
  intro y hy
  rw [Tags.mem_ball,sep_symm,← (mem_filter.mp hy).2]
  exact hb y

omit [Fintype α] [NeZero L] in
theorem anchor_count {b : Site L → C} (hb : Crowded b Q) :
    (L:ℝ)^3 ≤ (Q:ℝ) * #C := by
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,site_card,Nat.cast_pow,Fintype.card_coe]
    using hb.sum (fun _ => 1) (fun _ => zero_le_one)

omit [NeZero L] in
theorem headcount : Crowded (fun z : Axis × Site L => z.2) 3 := by
  intro x
  rw [count_site]
  refine (card_le_card_of_injOn (fun z : Axis × Site L => z.1)
    (t := univ) (fun _ _ => mem_univ _) ?_).trans_eq (by simp [Axis])
  exact fun _ ha _ hb he => Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem paths_packed {U V : β → α} {x₀ : β → Site L} {K : Matrix α α ℝ}
    (hw : width R ≤ L) (hs : Crowded s J) (hx : Crowded x₀ J)
    (hq : width R ^ 3 * J ≤ Q)
    (hp : ∀ y, Sweep.Chain.Connected K Q (vicinityAt s (x₀ y) R) (U y) (V y)) :
    Local K Q U V := by
  refine ⟨fun y => vicinityAt s (x₀ y) R,fun y => ?_,fun x => ?_,hp⟩
  · exact (packed_set hw hs (o := x₀ y) (fun z hz => mem_vicinityAt.mp hz)).trans hq
  refine (packed_set hw hx (o := s x) ?_).trans hq
  intro y hy
  rw [sep_symm]
  exact mem_vicinityAt.mp (mem_filter.mp hy).2

end Mott.Wind.Resolvent
