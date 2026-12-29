module

public import Sweep.SoftGradient

/-! # Uniqueness and constant shifts for the killed Green operator -/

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


open Spray

variable (S : Spray α)

theorem coercive (ht : transversal f (positiveSet S)) (hc : mesh f P = B)
    {u : α → ℝ} (h : action S f B u = 0) (hz : z ∈ B) : u z = 0 := by
  have hn (x : α) (_ : x ∈ B) := add_nonneg (sq_nonneg (stepDiff S f u x))
    (mul_nonneg (leak_nonneg S x) (sq_nonneg (u x)))
  rw [action,← sum_add_distrib] at h
  have he := (sum_eq_zero_iff_of_nonneg hn).mp h
  obtain ⟨x,hx⟩ := ht _ (listed f z)
  obtain ⟨hx,hp⟩ := mem_inter.mp hx
  have hm := covers (hc.symm ▸ hz : z ∈ mesh f P) (mem_loop.mp hx)
  rw [hc] at hm
  have hu : u x = 0 := by
    have hv : 0 < leak S x := mul_pos (mem_filter.mp hp).2 (by have := (S.bounds x).2; linarith)
    by_contra hne
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hv (sq_pos_of_ne_zero hne))))
      (he _ hm)
  suffices z ∈ B ∧ u z = 0 from this.2
  refine follow (A := fun x => x ∈ B ∧ u x = 0) ⟨hm,hu⟩ (mem_loop.mp hx).symm ?_
  rintro y ⟨hy,hy'⟩
  have hg := he y hy
  simp only [stepDiff,hy',mul_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero,sq_eq_zero_iff] at hg
  exact ⟨(closed hc y).mpr hy,hg⟩

def Solves (B : Finset α) (c : Toss ι) (q u : α → ℝ) :=
  Flat D B c u ∧ ∀ a, Flat D B c a →
    ∑ z ∈ B, stepDiff S (D.run c) u z * a (D.run c z) =
    ∑ z ∈ B, q z * a (D.run c z)

theorem solves (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) : Solves D S B c q (incoming D S B q) :=
  ⟨flat_incoming D S hs hb hc q,fun _ => green D S hs hb hc q⟩

omit [Fintype ι] in
theorem unique_of_solves (hs : Covers D S) (hc : mesh (D.run c) P = B) {u v : α → ℝ}
    (hu : Solves D S B c q u) (hv : Solves D S B c q v) (hz : z ∈ B) : u z = v z := by
  let d := fun x => u x - v x
  have hd : Flat D B c d := fun i hl hr => by dsimp [d]; rw [hu.1 i hl hr,hv.1 i hl hr]
  apply sub_eq_zero.mp
  apply coercive S (hs.1 c) hc (u := d) _ hz
  have he (x : α) : stepDiff S (D.run c) d x =
      stepDiff S (D.run c) u x - stepDiff S (D.run c) v x := by
    dsimp [d,stepDiff]; ring
  rw [integration S hc]
  simp only [he,sub_mul,sum_sub_distrib,hu.2 d hd,hv.2 d hd,sub_self,mul_zero]

theorem incoming_shift (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (t : ℝ) (hz : z ∈ B) :
    incoming D S B (fun z => q z - t * S.p z) z = incoming D S B q z - t := by
  refine unique_of_solves D S hs hc (solves D S hs hb hc _)
    (v := fun z => incoming D S B q z - t) ⟨?_,?_⟩ hz
  · intro i hl hr
    dsimp only
    rw [flat_incoming D S hs hb hc q i hl hr]
  intro u hu
  have he (x : α) : stepDiff S (D.run c) (fun z => incoming D S B q z - t) x =
      stepDiff S (D.run c) (incoming D S B q) x - t * S.p x := by unfold stepDiff; ring
  simp only [he,sub_mul,sum_sub_distrib,green D S hs hb hc q hu]

end Mott.Wind.Resolvent
