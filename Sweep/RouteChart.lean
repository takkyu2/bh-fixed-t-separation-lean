module

public import Sweep.RouteCost
public import Sweep.IsleEvent

/-! # The spatial comparison criterion follows from local agreement at every site -/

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
variable [NeZero L] {ε : ℝ}

def routeCost (J R : ℕ) := width (R+1) ^ 3 * (J+3)

theorem agreement.paths (hb : D.Built) (hc : mesh (D.run c) P = B)
    (he : Embedded D s q₃) (hs : Crowded s J) (hr : r ≤ R+1)
    (hw : width (R+1) ≤ L) (ha : ∀ o, agreement D B s M r R o) :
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
    exact agree_path hb hc he (by omega) hi x (b (s x))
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
  exact agree_path hb hc he (by omega) hi (b (Mott.ahead x i)) (b x)
    (hh x _ (ha' _) h')

theorem agreement.normal (hb : D.Built) (hc : mesh (D.run c) P = B)
    (he : Embedded D s q₃) (hs : Crowded s J) (hr : r ≤ R+1)
    (hw : width (R+1) ≤ L) (ha : ∀ o, agreement D B s M r R o)
    (hε : 0 < ε) (hsz : (width r:ℝ)^3 ≤ ε * (L:ℝ)^3) :
    ¬ outlier D ε s (2*(routeCost J R)^3) M c B := by
  rintro ⟨_,hn⟩
  obtain ⟨b,hb',hg⟩ := agreement.paths hb hc he hs hr hw ha
  refine hn ⟨?_,b,hg.compare (live_markov D hb (mesh_invariant (core_isolated D hc M).2.1))⟩
  have hd := anchor_count hb'
  rw [Nat.cast_pow] at hd
  have h₁ : 0 < (width r:ℝ)^3 := by unfold width; positivity
  apply le_of_mul_le_mul_left _ h₁
  rw [mul_one,mul_left_comm]
  exact hsz.trans (mul_le_mul_of_nonneg_left hd hε.le)

end Mott.Wind.Resolvent
