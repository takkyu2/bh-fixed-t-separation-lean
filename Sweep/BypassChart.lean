module

public import Sweep.BypassRepair

/-! # Path comparison on the graph left after a single open exposure -/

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
variable {A₁ : Finset α} {h m n k : ℕ} {p₁ p₂ : Site L}

variable {H K : ℕ} {v₁ v₂ : Site L} {l : Site L → α}

variable [NeZero L]

theorem closeAgreement.paths (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hs : Crowded s J) (hr : r ≤ R+1)
    (hw : width (R+1) ≤ L) (ha : ∀ o, closeAgreement D B s M r R o) :
    ∃ b : Site L → corePart D M B, Crowded b (width r ^ 3) ∧
      Sweep.Chain.Chart (live D (corePart D M B) c) (place s _) b (routeCost J R) := by
  choose a ha' ht hh using ha
  let C := corePart D M B
  let b : Site L → C := fun o => ⟨a o,ha' o⟩
  have hi := core_isolated D hc M
  have hQ : J+3 ≤ routeCost J R :=
    Nat.le_mul_of_pos_left _ (pow_pos (by unfold width; omega) _)
  have hQ' : width (R+1)^3 ≤ routeCost J R := Nat.le_mul_of_pos_right _ (by omega)
  have hz : width r ≤ width (R+1) := by unfold width; omega
  have hg : Crowded b (width r ^ 3) :=
    packed_anchor (s := place s C) (hz.trans hw) ht
  have hm : Crowded (place s C) (J+3) :=
    fun x => (crowded_place hs C x).trans (by omega)
  refine ⟨b,hg,by omega,fun z => (hm z).trans hQ,
    fun x => (hg x).trans ((Nat.pow_le_pow_left hz _).trans hQ'),?_,?_⟩
  · refine paths_packed (x₀ := place s C) hw hm hm le_rfl ?_
    intro x
    exact short_path hb hc (by omega) hi x (b (s x))
      (hh _ x x.property (by simp [place]))
  have hc' : Crowded (fun z : Axis × Site L => z.2) (J+3) :=
    fun x => headcount x |>.trans (by omega)
  refine paths_packed hw hm hc' le_rfl ?_
  rintro ⟨i,x⟩
  have h' : separation x (s (a (Mott.ahead x i))) ≤ r+1 := by
    have hn := (ahead_sep x x i).2
    rw [sep_self] at hn
    exact (sep_triangle _ (Mott.ahead x i) _).trans ((Nat.add_le_add hn (ht _)).trans_eq
      (by omega))
  exact short_path hb hc (by omega) hi (b (Mott.ahead x i)) (b x)
    (hh x _ (ha' _) h')


theorem repaired_compare (hb : D.Built) (hc : mesh (D.run c) P = B)
    (he : oneExit D B s) (hs : Crowded s J)
    (ha : ∀ o, farBoth p₁ p₂ H o → closeAgreement D B s m r R o)
    (hw : width (repairedRange H r R + 1) ≤ L)
    (hm : width (shellRange H r)^3 * J ≤ M)
    (h₀ : m ≤ M) (hl : 2*scope M r ≤ L) :
    ∃ b, Compare (live D (corePart D M B) c) (place s _) b
      (2 * (routeCost J (repairedRange H r R))^3) := by
  have h₁ : width (shellRange H r) ≤ L := by unfold width repairedRange at *; omega
  have h₂ : offsetRange H r ≤ repairedRange H r R + 1 := by
    unfold repairedRange shellRange reserve; omega
  obtain ⟨b,_,h⟩ := closeAgreement.paths hb hc hs h₂ hw (repair hb hc he hs ha h₁ hm h₀ hl)
  exact ⟨b,h.compare (live_markov D hb (mesh_invariant (core_isolated D hc M).2.1))⟩

end Mott.Wind.Resolvent
