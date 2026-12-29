module

public import Sweep.OrbitClock

/-! # One reference value for all observations far from the probes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}

variable {G₀ : ℕ → Node → Prop} {D : Node → Prop} {o w : Node} {z₀ : Port p N M}
  {h : ℝ} {f : Port p N M → ℝ}


variable [Fintype ι] (I : Current (plain T) B₀.machine P c)
  {r : ℕ} {a₀ : Fin r → Node}
variable (ht : T ⊆ P) (hp : OnCuts P) (hf : B₀.Passage ℓ A₀)
  (hw : 33*ℓ.B ≤ H) (hm : 0 < M) (hsq : B₀.OrderedTags)
  (hk : k+1 ≤ ℓ.d) (hg : Spacious ℓ m M k r P.card δ)
  (hx : B₀.Window ℓ A₀ P c k r x)


def slack (m M : ℕ) (δ : ℝ) := ((m:ℝ)+1) * (M * (2*δ)) + δ

include ht hp hw hk hg hx hf hm hsq

theorem same_clock (j₀ j : Fin m) (hi : i ≠ 0) :
    tone ℓ A₀ I j i + δ ≤ tone ℓ A₀ I j₀ (Fin.last M) + slack m M δ := by
  let F (j : Fin m) := tone ℓ A₀ I j (Fin.last M)
  have hh (j : Fin m) (u : Fin (M+1)) (hu : u ≠ 0) :
      tone ℓ A₀ I j u ≤ F ((finRotate m).symm j) + M * (2*δ) :=
    along_rows (tone ℓ A₀ I j) (rise I ht hp hf hw hm hsq hk hg hx j) hg.nonneg u hu
  have hr (j : Fin m) : F (finRotate m j) ≤ F j + M * (2*δ) := by
    have he := hh (finRotate m j) (Fin.last M) (fun h => hm.ne' (congrArg Fin.val h))
    rw [symm_apply_apply] at he
    exact he
  have hd := hg.nonneg
  have hc := circle_rise j₀ F hr (by positivity) ((finRotate m).symm j)
  change _ ≤ F j₀ + _
  unfold slack
  linarith only [hc,hh j i hi]

omit hx in
theorem distant (hv : B₀.Reachable ℓ A₀ P c k r v) (j₀ : Fin m) :
    I.outflow v ≤ tone ℓ A₀ I j₀ (Fin.last M) + slack m M δ := by
  have ht' {i : Fin (M+1)} (j) (hi : i ≠ 0) := same_clock I ht hp hf hw hm hsq hk hg hv.1 j₀ j hi
  rcases (I.out_unit v).1.eq_or_lt with he|he
  · have hi : Fin.last M ≠ 0 := fun h => hm.ne' (congrArg Fin.val h)
    linarith only [he,low I ht hp hw hk hg hv.1 j₀ hi,ht' j₀ hi]
  obtain ⟨w,hs,z,hz,hh⟩ := from_far I ht hp hk hf hg hv I ht he
  by_cases hi : z.1.1 = 0
  swap
  · exact hh.trans ((read_near I ht hp hf hw hm hs hz (by decide) hi
      (he.trans_le hh)).trans (ht' _ hi))
  obtain ⟨y,hy,hu,hb⟩ := previous_cut I ht hp hf hw hm hs hz (by decide)
  have hn : Within m 2 w (B₀.node ((B₀.atlas (B₀.tag z.2)).mark z.1.1 y)) := by
    rw [column_back hm hu]
    exact hz.trans (spatial _ hy)
  rw [hi] at hn hb
  obtain ⟨a,ha,hc⟩ := preceding I ht hp hf hw hm hs hsq hn (by decide) (i := Fin.last M)
    (by rw [finRotate_last]; rfl)
  have he' := (hh.trans hb).trans hc
  have hi' : Fin.last M ≠ 0 := fun h => hm.ne' (congrArg Fin.val h)
  exact he'.trans ((read_near I ht hp hf hw hm hs ha (by decide) hi'
    (he.trans_le he')).trans (ht' _ hi'))

end Stack
end Atlas
end Mott
