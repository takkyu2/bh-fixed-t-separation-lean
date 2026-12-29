module

public import Sweep.CutPower
public import Sweep.SoftMesh

/-! # Physical vertices kept by the compressed lattice circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} {r w h ε : ℝ}
variable [NeZero K] (B : Book τ L K n m p d)

def movers :=
  univ.filter (fun z => B.chart.dest z ≠ B.chart.site z)

def coordinate (i : Axis) (z : Port p n m) : ℝ := (B.chart.site z i).val

theorem disp_bound (i : Axis) (z : Port p n m) : |disp B i z| ≤ 1 := by
  rw [disp,filmD_site]
  have ht := B.follows_edge z
  have hc (x y : Site L) (hy : y ∈ (cubicGraph L).hood x) :
      |L * seam i x y + ((y i).val:ℝ) - (x i).val| ≤ 1 := by
    rcases mem_insert.mp hy with rfl|hy
    · simp [seam_diag]
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    rw [← (mem_filter.mp he).2,seam_edge B.large]
    have hh : ((dst e i).val:ℝ) - (src e i).val + L * (across e i:ℝ) = (Mott.step e i:ℝ) := by
      exact_mod_cast edge_lift e i
    rw [show L * (across e i:ℝ) + (dst e i).val - (src e i).val = Mott.step e i by
      linarith only [hh]]
    unfold Mott.step
    split_ifs <;> norm_num
  exact hc _ _ ht

variable [NeZero p] [Fintype τ]

def activeFilm := row p n m ∪ movers B ∪ univ.image B.right

omit [Fintype τ] in
theorem left_moves (a : B.Mark) : B.left a ∈ movers B := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [B.launch_dest a (B.left_time a) (.inl (B.left_site a)),B.left_site]
  exact (B.valid a).diff.symm

theorem active_count : #(activeFilm B) ≤ p + 2 * #(movers B) := by
  have hs : univ.image B.left ⊆ movers B := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact left_moves B a
  have ht := card_le_card hs
  rw [card_image_of_injective _ (show Function.Injective B.left from B.contacts.first)] at ht
  unfold activeFilm
  refine (card_union_le _ _).trans ?_
  have hu := card_union_le (row p n m) (movers B)
  rw [row_card] at hu
  have hh := card_image_le (s := univ) (f := B.right)
  omega

theorem off_movie {z : Port p n m} (hz : z ∉ activeFilm B) :
    B.chart.dest z = B.chart.site z := by
  by_contra h
  exact hz (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))

end Mott.Wind.Resolvent
