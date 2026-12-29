module

public import Sweep.Segment

/-! # Lifting a whole physical segment through consecutive returns to the section -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spray
set_option synthInstance.maxSize 512

variable {α : Type} {f g : Perm α} {x y : α} {I J : Finset α} {w : α → ℝ} {v : ℝ}


variable [Fintype α] [DecidableEq α] {p d : ℕ} {Z : Fin p ↪ α} {σ : Wiring p}

def tower (f : Perm α) (Z : Fin p ↪ α) (d : ℕ) (A : Finset (Fin p)) :=
  univ.filter fun z => ∃ i ∈ A, ∃ j < d, (f^j) (Z i) = z

theorem tower_mem {A : Finset (Fin p)} {z : α} :
    z ∈ tower f Z d A ↔ ∃ i ∈ A, ∃ j < d, (f^j) (Z i) = z := by simp [tower]

theorem tower_zero {A : Finset (Fin p)} {i : Fin p} (hd : 0 < d) (hi : i ∈ A) :
    Z i ∈ tower f Z d A := tower_mem.mpr ⟨i,hi,0,hd,rfl⟩

theorem tower_segment {A : Finset (Fin p)} (ha : Segment σ A)
    (he : SectionOf f σ Z) (hp : ∀ i, (f^d) (Z i) = Z (σ i)) :
    Segment f (tower f Z d A) := by
  have last {i : Fin p} {j : ℕ} (hi : i ∈ A) (hj : j < d)
      (hn : f ((f^j) (Z i)) ∉ tower f Z d A) : j+1 = d ∧ σ i ∉ A := by
    rw [← Perm.mul_apply,← pow_succ'] at hn
    have hl : j + 1 = d := by
      by_contra h
      exact hn (tower_mem.mpr ⟨i,hi,j+1,by omega,rfl⟩)
    rw [hl,hp] at hn
    exact ⟨hl,fun hs => hn (tower_zero (by omega) hs)⟩
  constructor
  · intro x hx y hy
    obtain ⟨i,hi,k,_,rfl⟩ := tower_mem.mp hx
    obtain ⟨j,hj,l,_,rfl⟩ := tower_mem.mp hy
    exact Perm.sameCycle_pow_left.mpr (Perm.sameCycle_pow_right.mpr ((he i j).mpr (ha.along i hi j hj)))
  intro x hx hn y hy hm
  obtain ⟨i,hi,k,hk,rfl⟩ := tower_mem.mp hx
  obtain ⟨j,hj,l,hl,rfl⟩ := tower_mem.mp hy
  obtain ⟨hk',hi'⟩ := last hi hk hn
  obtain ⟨hl',hj'⟩ := last hj hl hm
  rw [ha.exit i hi hi' j hj hj',show k = l by omega]

theorem tower_sum (hd : 0 < d) (hr : ∀ i j, ∀ {l : ℕ}, l < d →
    (f^l) (Z i) = Z j → l = 0 ∧ i = j) (A : Finset (Fin p)) (u : Fin p → ℝ) :
    ∑ x ∈ tower f Z d A, lift Z u x = ∑ i ∈ A, u i := by
  have hs : A.map Z ⊆ tower f Z d A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact tower_zero hd hi
  rw [← sum_subset hs ?_,sum_map]
  · simp only [lift_at]
  intro z hz hn
  apply lift_away
  rintro ⟨j,rfl⟩
  obtain ⟨i,hi,l,hl,he⟩ := tower_mem.mp hz
  exact hn (mem_map.mpr ⟨i,hi,congrArg Z (hr i j hl he).2⟩)

theorem lift_focus (hd : 0 < d) (he : SectionOf f σ Z) (hp : ∀ i, (f^d) (Z i) = Z (σ i))
    (hr : ∀ i j, ∀ {l : ℕ}, l < d → (f^l) (Z i) = Z j → l = 0 ∧ i = j) (u : Fin p → ℝ) :
    focus σ u ≤ focus f (lift Z u) := by
  apply max_le_max
  · exact (lift_squares Z u he).symm.le
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply peak_le
  intro I hI
  rw [← tower_sum hd hr I]
  exact (tower_segment hI he hp).le _

end Mott.Spray
