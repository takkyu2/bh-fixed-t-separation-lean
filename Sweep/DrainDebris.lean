module

public import Sweep.DrainSmall

/-! # Only one of the short residual orbits can use the artificial connection -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}


theorem short_except (h : mesh g U = U) (hs : ∀ z ∈ U, #(loop g z) ≤ m)
    (hx : x ∉ U) (hg : g = swap x y * f) :
    ∃ T ⊆ U, mesh f T = T ∧ (∀ z ∈ T, #(loop f z) ≤ m) ∧ #(U \ T) ≤ m := by
  let T := U \ loop g y
  have hh : mesh g T = T := by
    apply mesh_invariant
    intro z
    simp only [T,Finset.mem_sdiff,closed h,loop_closed (listed g y)]
  have he (z) (hz : z ∈ T) : g z = f z := by
    have ht := mem_sdiff.mp ((closed hh z).mpr hz)
    have hn : g z ≠ x := fun h => hx (h ▸ ht.1)
    have hu : g z ≠ y := fun h => ht.2 (h ▸ own _ _)
    have ha : swap x y (g z) = f z := by simp [hg,Perm.mul_apply]
    rwa [swap_apply_of_ne_of_ne hn hu] at ha
  refine ⟨T,sdiff_subset,mesh_same hh he,fun z hz => ?_,?_⟩
  · rw [← loop_same (f := g) (g := f) (x := z) (fun w hw =>
      he w (follow hz (mem_loop.mp hw) (fun u => (closed hh u).mpr)))]
    exact hs z (mem_sdiff.mp hz).1
  rcases (U \ T).eq_empty_or_nonempty with he | ⟨z,hz⟩
  · simp [he]
  have ht : U \ T ⊆ loop g y := by
    intro w hw
    exact by_contra fun hn => (mem_sdiff.mp hw).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,hn⟩)
  have hy : y ∈ U :=
    follow (mem_sdiff.mp hz).1 (mem_loop.mp (ht hz)).symm fun u => (closed h u).mpr
  exact (card_le_card ht).trans (hs y hy)

def debris (α : Type) [Fintype α] (Q m : ℕ) :=
  2 * (6144000 * Q * (m:ℝ)^2 * Fintype.card α) + 2 * (48019 * (m:ℝ)^2)

theorem debris_pos (Q m : ℕ) : 0 ≤ debris α Q m := by unfold debris; positivity

omit [Fintype ι] in
theorem short_remnant (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L)
    (hs : Crowded s Q) (hQ : 1 ≤ Q) (hx : x ∈ P) (he : remnant D P x c = B)
    (j : Axis) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (R : ℝ) :
    (quartModes s q₃ R j hδ).mass (B \ corePart (reconnect D P x c) m B) ≤ debris α Q m := by
  let H := reconnect D P x c
  let U := B \ corePart H m B
  have hc : mesh (H.run c) (P.erase x) = B := he
  have hh : x ∉ B := by
    rw [← he]; exact (close_iff hx (next_mem (D.run c) hx) (D.run c)).mpr rfl
  obtain ⟨T,ht,hm,hu,hv⟩ := short_except
    (mesh_invariant (isolated_rest H hc (core_isolated H hc m)).2.1)
    (fun _ => short_excluded H hc) (fun h => hh (mem_sdiff.mp h).1)
    (f := D.run c) (y := nextPin (D.run c) P x) rfl
  let G := quartModes s q₃ R j hδ
  have h₁ := short_mass D hf hl hs hQ hm hu j hδ R
  have h₂ : G.mass (U \ T) ≤ 48019 * (m:ℝ)^2 := by
    refine (TestSet.cap_modes s (fun i z => (hf.2 i c z).1) R j hδ hδ' (U \ T)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast hv) _) (by norm_num)
  have h₃ := G.union_le (B := T) (C := U \ T) disjoint_sdiff
  rw [union_sdiff_of_subset ht] at h₃
  refine h₃.trans (add_le_add (mul_le_mul_of_nonneg_left (h₁.trans ?_) zero_le_two)
    (mul_le_mul_of_nonneg_left h₂ zero_le_two))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

end Mott.Wind.Resolvent
