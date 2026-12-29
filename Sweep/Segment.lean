module

public import Sweep.SpraySection
public import Sweep.Visit

/-! # Segments of one orbit and the largest signed excursion -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spray
set_option synthInstance.maxSize 512

variable {α : Type} {f g : Perm α} {x y : α} {I J : Finset α} {w : α → ℝ} {v : ℝ}


structure Segment (f : Perm α) (I : Finset α) : Prop where
  along : ∀ i ∈ I, ∀ j ∈ I, f.SameCycle i j
  exit : ∀ i ∈ I, f i ∉ I → ∀ j ∈ I, f j ∉ I → i = j

theorem segment_empty (f : Perm α) : Segment f ∅ := by constructor <;> simp

theorem segment_start (f : Perm α) (P : Finset α) (n : ℕ) (x : α) :
    Segment f (Marks.start f P n x) := by
  have hm (i) : i ∈ Marks.start f P n x ↔ ∃ k, k < n ∧ Marks.Reach f P x k ∧ (f^k) x = i := by
    simp [Marks.start,and_assoc]
  have hl {k l : ℕ} (hk : k < l) (hn : l < n) (hr : Marks.Reach f P x l) :
      f ((f^k) x) ∈ Marks.start f P n x :=
    (hm _).mpr ⟨k+1,by omega,hr.shorter hk,by rw [pow_succ',Perm.mul_apply]⟩
  constructor
  · intro i hi j hj
    obtain ⟨k,_,_,rfl⟩ := (hm _).mp hi
    obtain ⟨l,_,_,rfl⟩ := (hm _).mp hj
    exact Perm.sameCycle_pow_left.mpr (Perm.sameCycle_pow_right.mpr .rfl)
  intro i hi hn j hj hp
  obtain ⟨k,hk,hr,rfl⟩ := (hm _).mp hi
  obtain ⟨l,hl',hs,rfl⟩ := (hm _).mp hj
  rcases lt_trichotomy k l with h|h|h
  · exact (hn (hl h hl' hs)).elim
  · rw [h]
  exact (hp (hl h hk hr)).elim

variable [Fintype α]

def segments (f : Perm α) := univ.filter (Segment f)

theorem segments_nonempty (f : Perm α) : (segments f).Nonempty :=
  ⟨∅,mem_filter.mpr ⟨mem_univ _,segment_empty _⟩⟩

def peak (f : Perm α) (w : α → ℝ) :=
  (segments f).sup' (segments_nonempty f) fun I => (∑ i ∈ I, w i)^2

theorem Segment.le (h : Segment f I) (w : α → ℝ) : (∑ i ∈ I, w i)^2 ≤ peak f w :=
  le_sup' (fun J => (∑ i ∈ J, w i)^2) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem peak_le (h : ∀ I, Segment f I → (∑ i ∈ I, w i)^2 ≤ v) : peak f w ≤ v :=
  sup'_le _ _ fun I hi => h I (mem_filter.mp hi).2

theorem peak_pos (f : Perm α) (w : α → ℝ) : 0 ≤ peak f w :=
  (sq_nonneg _).trans ((segment_empty f).le w)

variable [DecidableEq α]

def focus (f : Perm α) (w : α → ℝ) := max (squares (group f) w) (peak f w / 36)

theorem Segment.control (h : Segment f I) (w : α → ℝ) :
    (∑ i ∈ I, w i)^2 ≤ 36 * focus f w := by
  have hh := le_max_right (squares (group f) w) (peak f w / 36)
  unfold focus; linarith only [h.le w,hh]

end Mott.Spray
