module

public import Sweep.District

/-! # Confinement across a full period, retaining both physical particles during an excursion -/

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


variable [NeZero L] [Fintype τ] [NeZero p] {a b : Fin p}

def Held (c : Toss B.Mark) (x : Site L) (π : Reel p n m) (a : Fin p) (t : Stamp n m) :=
  (B.Free t (B.chart.site (markPort π t a)) →
    B.chart.site (markPort π t a) ∈ B.district c x) ∧
  ∀ i, B.Ends i (B.chart.site (markPort π t a)) → (B.path i).inside t →
    B.Input i (markPort π (B.path i).a a) ∧
    B.chart.site (markPort π (B.path i).a a) ∈ B.district c x

theorem held_dest (ha : B.Aligned π)
    (ht : B.Held c x (B.contacts.replace c π) a t)
    (hf : B.Free (tick n m t) (B.chart.dest (markPort (B.contacts.replace c π) t a))) :
    B.chart.dest (markPort (B.contacts.replace c π) t a) ∈ B.district c x := by
  let ρ := B.contacts.replace c π
  by_cases he : B.Free t (B.chart.site (markPort ρ t a))
  · exact B.free_step he hf (ht.1 he)
  unfold Free at he
  push Not at he
  obtain ⟨i,hi,hb⟩ := he
  have hd := ((B.step_cover (markPort ρ t a) i).mpr (B.covers_of_serial i hb.1.le hb.2 hi)).2.2
  have he : t = (B.path i).b := by
    apply serial_injective
    refine le_antisymm hb.2 (not_lt.mp ?_)
    exact fun hh => hf i hd (((B.path i).inside_tick t).mpr ⟨hb.1.le,hh⟩)
  obtain ⟨hu,hs⟩ := ht.2 i hi hb
  have hh := B.exit_flip ha.follows c hu
  rw [ha.straight _ _ (B.flip_input c hu),exitAt,carry_mark] at hh
  rw [he,hh]
  exact B.flip_local hu hs

theorem held (ha : B.Aligned π) (hx : home B.chart a ∈ B.district c x) (t : Stamp n m) :
    B.Held c x (B.contacts.replace c π) a t := by
  let ρ := B.contacts.replace c π
  refine tick_induction (A := B.Held c x ρ a) ?_ ?_ t
  · exact ⟨fun _ => by rw [mark_zero]; exact hx,fun i hi hb => (B.free_zero _ i hi hb).elim⟩
  intro u hu ih
  have he := B.contacts.change_follows c ha.follows (markPort ρ u a)
  change B.chart.site (dial ρ _) = _ at he
  rw [mark_step,ite_eq_right hu,Perm.one_apply] at he
  unfold Held
  rw [he]
  refine ⟨fun hf => B.held_dest ha ih hf,?_⟩
  intro i hi hb
  obtain ⟨h₁,h₂⟩ := ((B.path i).inside_tick u).mp hb
  have hs := ((B.step_cover (markPort ρ u a) i).mp (B.covers_of_serial i h₁ h₂.le hi)).2.2
  rcases eq_or_lt_of_le h₁ with h|h
  · have heq := serial_injective h
    subst u
    exact ⟨B.input_iff.mpr ⟨rfl,hs⟩,ih.1 (B.free_start hs)⟩
  exact ih.2 i hs ⟨h,h₂.le⟩

theorem full_period (ha : B.Aligned π) (hx : home B.chart a ∈ B.district c x) :
    home B.chart (turn (B.contacts.replace c π) a) ∈ B.district c x := by
  have ht : tick n m (terminal n m) = (0,0) := by simp [terminal]
  let ρ := B.contacts.replace c π
  have hv := B.contacts.change_follows c ha.follows (markPort ρ (terminal n m) a)
  change B.chart.site (dial ρ _) = _ at hv
  rw [mark_step,ite_eq_left rfl,ht,mark_zero] at hv
  unfold home
  rw [hv]
  exact B.held_dest ha (B.held ha hx _) (by rw [ht]; exact B.free_zero _)

theorem orbit_held (ha : B.Aligned π) (hab : b ∈ orbit (turn (B.contacts.replace c π)) a) :
    home B.chart b ∈ B.district c (home B.chart a) := by
  exact follow (A := fun j => home B.chart j ∈ B.district c (home B.chart a))
    Geo.patch_mem (mem_filter.mp hab).2 (fun _ h => B.full_period ha h)

def inhabitants (c : Toss B.Mark) (x : Site L) :=
  ∑ y ∈ B.district c x, (initial B.z y:ℝ)

theorem orbit_size (ha : B.Aligned π) (c : Toss B.Mark) (a : Fin p) :
    ((orbit (turn (B.contacts.replace c π)) a).card:ℝ) ≤
      B.inhabitants c (home B.chart a) := by
  let R := B.district c (home B.chart a)
  have he := home_sum B.chart (fun x => if x ∈ R then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at he
  rw [show univ.filter (fun y => y ∈ R) = R by ext; simp] at he
  refine le_trans ?_ he.le
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card fun b hb => mem_filter.mpr
    ⟨mem_univ _,B.orbit_held ha hb⟩)

end Mott.Book
