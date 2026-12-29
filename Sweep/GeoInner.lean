module

public import Sweep.GeoStar
public import Sweep.GeoPrice

/-! # Open path edges and closed internal chords are independent trials -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits
variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

variable [DecidableEq S] {C : Finset (Finset S)}

def wire (f : ℕ → S) (u : S) (i : ℕ) : Finset S := {u,f i}

def inner (A : S → Finset S) (f : ℕ → S) (j : ℕ) :=
  (range j).filter fun i => f i ∈ A (f j)

def innerTest (A : S → Finset S) (f : ℕ → S) (j : ℕ) (C : Finset (Finset S)) :=
  ∏ i ∈ inner A f j, mask (j-i = 1) (wire f (f j) i) C

def skeleton (A : S → Finset S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) :=
  ∏ j ∈ range (n+1), innerTest A f j C

theorem wire_cancel {v x y : S} (he : ({v,x} : Finset S) = {v,y}) : x = y := by
  have h : x ∈ ({v,y} : Finset S) := by rw [← he]; simp
  have h' : y ∈ ({v,x} : Finset S) := by rw [he]; simp
  simp only [mem_insert,mem_singleton] at h h'
  grind

theorem wire_inj (h : Route A f n) (v : S) {T : Finset ℕ} (ht : ∀ j ∈ T, j ≤ n) :
    Set.InjOn (wire f v) T := by
  intro i hi j hj he
  exact h.inj i (ht i hi) j (ht j hj) (wire_cancel he)

theorem mem_inner : i ∈ inner A f j ↔ i < j ∧ f i ∈ A (f j) := by simp [inner]

theorem inner_local (A : S → Finset S) (f : ℕ → S) (j : ℕ) :
    Reads ((inner A f j).image (wire f (f j))) (innerTest A f j) := by
  intro C D he
  refine prod_congr rfl fun i hi => mask_local _ _ C D ?_
  intro z hz
  rw [mem_singleton.mp hz]
  exact he _ (mem_image_of_mem _ hi)

theorem skeleton_local (A : S → Finset S) (f : ℕ → S) (n : ℕ) :
    Reads (track f n).powerset (skeleton A f n) := by
  intro C D he
  refine prod_congr rfl fun j hj => inner_local A f j C D ?_
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hu := Nat.le_of_lt_succ (mem_range.mp hj)
  exact he _ (mem_powerset.mpr (insert_subset (in_track.mpr ⟨j,hu,rfl⟩)
    (singleton_subset_iff.mpr (in_track.mpr ⟨i,(mem_inner.mp hi).1.le.trans hu,rfl⟩))))

theorem distinct_heads (h : Route A f n) (hj : j ≤ n) (hk : k ≤ n)
    (hne : j ≠ k) : Disjoint ((inner A f j).image (wire f (f j)))
      ((inner A f k).image (wire f (f k))) := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨l,hl,he⟩ := mem_image.mp he'
  have hi' := (mem_inner.mp hi).1
  have hl' := (mem_inner.mp hl).1
  have h₁ : f j ∈ wire f (f k) l := by rw [he]; simp [wire]
  have h₂ : f k ∈ wire f (f j) i := by rw [← he]; simp [wire]
  simp only [wire,mem_insert,mem_singleton] at h₁ h₂
  have e₁ := h.inj j hj l (by omega) (h₁.resolve_left fun e => hne (h.inj _ hj _ hk e))
  have e₂ := h.inj k hk i (by omega) (h₂.resolve_left fun e => hne (h.inj _ hj _ hk e.symm))
  omega

theorem skeleton_nonneg (A : S → Finset S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) :
    0 ≤ skeleton A f n C := prod_nonneg fun _ _ =>
  prod_nonneg fun _ _ => mask_nonneg _ _ _

variable [Fintype S]

theorem inner_avg (h : Route A f n) (hj : j ≤ n) :
    avg coin univ (innerTest A f j) =
      ∏ i ∈ range (n+1), wedge A f actual i j := by
  have hi := wire_inj h (f j) (T := inner A f j)
    (fun _ he => (mem_inner.mp he).1.le.trans hj)
  unfold innerTest
  rw [Bits.product _ _ _ (fun i => {wire f (f j) i})
    (fun i => mask (j-i = 1) (wire f (f j) i)) (fun _ _ => mask_local _ _)
      (fun i he k hk hne => by
        simpa using (show wire f (f j) i ≠ wire f (f j) k from fun e => hne (hi he hk e)))]
  simp only [mask_avg,wedge,actual]
  rw [show inner A f j = (range (n+1)).filter (fun i => i < j ∧ f i ∈ A (f j)) by
    ext i
    rw [mem_filter,mem_range,mem_inner]
    exact ⟨fun h => ⟨by omega,h⟩,And.right⟩,prod_filter]
  exact prod_congr rfl fun i _ => by split_ifs <;> rfl

theorem skeleton_avg (h : Route A f n) :
    avg coin univ (skeleton A f n) = pairProduct A f n actual := by
  unfold skeleton
  rw [Bits.product _ _ _ (fun j => (inner A f j).image (wire f (f j))) (innerTest A f)
    (fun _ _ => inner_local _ _ _) (fun _ hj _ hk => distinct_heads h
      (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hk)))]
  exact prod_congr rfl fun _ hj => inner_avg h (Nat.le_of_lt_succ (mem_range.mp hj))

end Sweep.Geo
