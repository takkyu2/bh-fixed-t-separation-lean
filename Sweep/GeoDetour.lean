module

public import Sweep.GeoBfs

/-! # An exterior site gives at most one competing two-step route -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits
variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

variable [DecidableEq S] {C : Finset (Finset S)}
variable {x y z : S}

def lit (A : S → Finset S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) (u : S) :=
  (contacts A f n u).filter fun i => wire f u i ∈ C

def turnAt (A : S → Finset S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) (u : S) (i : ℕ) :=
  i ∈ lit A f n C u ∧ i+2 ∈ lit A f n C u

def double (A : S → Finset S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) (u : S) :=
  ∃ i, turnAt A f n C u i

theorem mem_lit : i ∈ lit A f n C u ↔ i ≤ n ∧ Joined A C u (f i) := by
  rw [lit,mem_filter,in_contacts,Joined,wire,and_assoc]

theorem lit_test : test (contacts A f n u) (wire f u) (lit A f n C u) C = 1 :=
  test_one fun i hi => by simp [lit,hi]

theorem Shortest.spacing (hA : Network A) (h : Shortest A C x f n)
    (hi : i ∈ lit A f n C u) (hj : j ∈ lit A f n C u) (hij : i < j) : i+2 = j := by
  obtain ⟨hi,ei⟩ := mem_lit.mp hi
  obtain ⟨hj,ej⟩ := mem_lit.mp hj
  by_contra he
  by_cases h' : i+1 = j
  · exact hA.triangle (h.path i (by omega)).1 ei.1 (h'.symm ▸ ej.1)
  apply (h.level j hj).2 (i+2) (by omega)
  rw [ball]
  exact .inr ⟨u,by rw [ball]; exact .inr ⟨f i,(h.level i hi).1,ei.rev hA⟩,ej⟩

theorem Shortest.exact_pair (hA : Network A) (h : Shortest A C x f n)
    (hd : turnAt A f n C u i) : lit A f n C u = {i,i+2} := by
  ext j
  simp only [mem_insert,mem_singleton]
  refine ⟨?_,by rintro (rfl|rfl); exact hd.1; exact hd.2⟩
  intro hj
  rcases lt_trichotomy i j with e|e|e
  · exact .inr (h.spacing hA hd.1 hj e).symm
  · exact .inl e.symm
  have := h.spacing hA hj hd.2 (by omega)
  omega

theorem Shortest.low (hA : Network A) (h : Shortest A C x f n) (u : S) :
    (if double A f n C u then (1/2:ℝ) else 1) ≤ starAt A f n u C := by
  let T := contacts A f n u
  let g := wire f u
  let B := lit A f n C u
  have he : test T g B C = 1 := lit_test
  have h₀ : 0 ≤ test T g ∅ C := test_nonneg _ _ _ _
  have h₁ : 0 ≤ ∑ i ∈ T, test T g {i} C := sum_nonneg fun _ _ => test_nonneg _ _ _ _
  have h₂ : 0 ≤ ∑ i ∈ starts T 2, test T g {i,i+2} C * (1/2) :=
    sum_nonneg fun _ _ => mul_nonneg (test_nonneg _ _ _ _) (by norm_num)
  unfold starAt star
  split
  next hd =>
    obtain ⟨i,hi⟩ := hd
    have hm : i ∈ starts T 2 := mem_filter.mpr ⟨(mem_filter.mp hi.1).1,
      (mem_filter.mp hi.2).1⟩
    have hx : B = {i,i+2} := h.exact_pair hA hi
    rw [hx] at he
    have hu := single_le_sum (f := fun j => test T g {j,j+2} C * (1/2))
      (fun _ _ => mul_nonneg (test_nonneg _ _ _ _) (by norm_num)) hm
    rw [he,one_mul] at hu
    exact hu.trans (le_add_of_nonneg_left (add_nonneg h₀ h₁))
  next hd =>
    by_cases hp : B.Nonempty
    · obtain ⟨i,hi⟩ := hp
      have hx : B = {i} := by
        ext j
        rw [mem_singleton]
        refine ⟨fun hj => ?_,by rintro rfl; exact hi⟩
        rcases lt_trichotomy i j with e|e|e
        · exact (hd ⟨i,hi,(h.spacing hA hi hj e).symm ▸ hj⟩).elim
        · exact e.symm
        exact (hd ⟨j,hj,(h.spacing hA hj hi e).symm ▸ hi⟩).elim
      have hm : i ∈ T := (mem_filter.mp hi).1
      rw [hx] at he
      have hu := single_le_sum (f := fun j => test T g {j} C)
        (fun _ _ => test_nonneg _ _ _ _) hm
      rw [he] at hu
      exact hu.trans ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right h₂))
    rw [not_nonempty_iff_eq_empty.mp hp] at he
    exact he.ge.trans ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂))

end Sweep.Geo
