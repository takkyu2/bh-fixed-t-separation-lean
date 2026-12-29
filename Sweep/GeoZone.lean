module

public import Sweep.GeoDecay

/-! # Stopping the independent graph at a finite first-arrival layer -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Finset S}
  {x y : S} {n : ℕ} {C D : Finset (Finset S)}

def zone (A : S → Finset S) (x : S) (n : ℕ) (C : Finset (Finset S)) :=
  univ.filter (ball A C x n)

theorem mem_zone : y ∈ zone A x n C ↔ ball A C x n y := by simp [zone]

omit [Fintype S] in
theorem ball_more (h : ball A C x n y) : ball A C x (n+1) y := by
  rw [ball]; exact .inl h

omit [Fintype S] in
theorem ball_mono {k : ℕ} (h : ball A C x k y) (hk : k ≤ n) : ball A C x n y := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ball_more ih

theorem center (A : S → Finset S) (C : Finset (Finset S)) (x : S) (n : ℕ) :
    x ∈ zone A x n C := mem_zone.mpr (ball_mono (show ball A C x 0 x from rfl) (Nat.zero_le n))

theorem mem_sphere : y ∈ sphere A C x (n+1) ↔ ball A C x (n+1) y ∧ ¬ball A C x n y := by
  rw [sphere,mem_filter]
  refine ⟨fun h => ⟨h.2.1,h.2.2 _ (by omega)⟩,fun h => ⟨mem_univ _,h.1,?_⟩⟩
  exact fun i hi he => h.2 (ball_mono he (by omega))

theorem frontier (h : x ∈ zone A y n C) {z : S} (hz : Joined A C x z) :
    z ∈ zone A y n C ∨ z ∈ sphere A C y (n+1) := by
  rw [mem_zone,mem_sphere]
  exact or_iff_not_imp_left.mpr fun hn =>
    ⟨by rw [ball]; exact .inr ⟨x,mem_zone.mp h,hz⟩,hn⟩

theorem zone_bound (hA : Network A) (x : S) (C : Finset (Finset S)) (n : ℕ) :
    (zone A x n C).card ≤ 7^n := by
  induction n with
  | zero => rw [show zone A x 0 C = {x} by ext; rw [mem_zone,ball,mem_singleton]]; simp
  | succ n ih =>
    let U := zone A x n C
    have h : zone A x (n+1) C ⊆ U ∪ U.biUnion A := by
      intro y hy
      rw [mem_zone,ball] at hy
      rcases hy with hy|⟨z,hz,he⟩
      · exact mem_union_left _ (mem_zone.mpr hy)
      exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_zone.mpr hz,he.1⟩)
    have ht : (U.biUnion A).card ≤ U.card * 6 :=
      card_biUnion_le_card_mul _ _ _ fun z _ => hA.six z
    rw [pow_succ]
    exact (card_le_card h).trans ((card_union_le _ _).trans
      ((Nat.add_le_add ih (ht.trans (Nat.mul_le_mul_right _ ih))).trans (by omega)))

theorem sphere_bound (hA : Network A) (x : S) (C : Finset (Finset S)) (n : ℕ) :
    (sphere A C x n).card ≤ 7^n := by
  refine (card_le_card ?_).trans (zone_bound hA x C n)
  exact fun _ h => mem_zone.mpr (mem_filter.mp h).2.1

def incident (U : Finset S) := univ.filter fun e : Finset S => ∃ x ∈ U, x ∈ e

theorem ball_agrees (h : ∀ e ∈ incident (zone A x n C), e ∈ C ↔ e ∈ D) :
    ∀ k ≤ n+1, ∀ y, ball A C x k y ↔ ball A D x k y := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro hk y
    rw [ball,ball,← ih (by omega)]
    refine or_congr_right <| exists_congr fun z => ?_
    rw [← ih (by omega)]
    refine and_congr_right fun hz => ?_
    have he : ({z,y} : Finset S) ∈ incident (zone A x n C) :=
      mem_filter.mpr ⟨mem_univ _,z,mem_zone.mpr (ball_mono hz (by omega)),by simp⟩
    exact and_congr_right fun _ => h _ he

def peek (A : S → Finset S) (x : S) (n : ℕ) (C : Finset (Finset S)) :=
  (zone A x n C,sphere A C x (n+1))

theorem peek_agrees (h : ∀ e ∈ incident (zone A x n C), e ∈ C ↔ e ∈ D) :
    peek A x n C = peek A x n D := by
  have hi := ball_agrees h
  refine Prod.ext (Finset.ext fun z => mem_zone.trans
    ((hi _ (by omega) z).trans mem_zone.symm)) ?_
  exact Finset.ext fun z => mem_sphere.trans
    ((and_congr (hi _ le_rfl z) (not_congr (hi _ (by omega) z))).trans mem_sphere.symm)

end Sweep.Geo
