module

public import Sweep.OrbitStep

/-! # Comparing consecutive nonzero row means by following the current -/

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

include ht hp hw hk hg hx in
theorem reads (j : Fin m) (hi : i ≠ 0) :
    ∃ o y, sheltered ℓ A₀ I δ o ∧
      Within m 1 o (B₀.node ((B₀.atlas j).mark i y)) ∧
      |(B₀.atlas j).value I i y - tone ℓ A₀ I j i| ≤ δ := by
  obtain ⟨o,ho,hs⟩ := at_row I ht hp hk hg hx j
  obtain ⟨y,hn,hy⟩ := representative I ht hp hw hs ho hi
  have hm : 0 < M := by by_contra! hv; exact hi (Fin.ext (by simp; omega))
  refine ⟨o,y,hs,?_,hs.2.close _ _ _ hy⟩
  rw [column_back hm hy.2.2.2.1]
  have he : o = (j.val,o.2) := Prod.ext ho rfl
  exact he.symm ▸ spatial j hn

include ht hp hw hk hg hx in
theorem low (j : Fin m) (hi : i ≠ 0) : -δ ≤ tone ℓ A₀ I j i := by
  obtain ⟨o,y,_,_,hd⟩ := reads I ht hp hw hk hg hx j hi
  have hn : 0 ≤ (B₀.atlas j).value I i y := (I.out_unit _).1
  linarith only [hn,(abs_le.mp hd).2]

include ht hp hw hk hg hx hf hm hsq

theorem rise (j : Fin m) (u : Fin M) :
    tone ℓ A₀ I j u.succ ≤
      (if u.castSucc = 0 then tone ℓ A₀ I ((finRotate m).symm j) (Fin.last M)
       else tone ℓ A₀ I j u.castSucc) + 2*δ := by
  obtain ⟨o,y,hs,hy,hb⟩ := reads I ht hp hw hk hg hx j (Fin.succ_ne_zero u)
  obtain ⟨w,hw',hh⟩ := preceding I ht hp hf hw hm hs hsq hy (by decide) (i := u.castSucc)
    (by rw [rotate_mid]; rfl)
  have he : tagBefore (B₀.tag ((B₀.atlas j).mark u.succ y).2) u.castSucc = j := by
    rw [name_tag,tagBefore,ite_eq_right (Fin.castSucc_ne_last u)]
  rw [he] at hw' hh
  have hb' : tone ℓ A₀ I j u.succ ≤ I.outflow ((B₀.atlas j).mark u.castSucc w) + δ :=
    (show tone ℓ A₀ I j u.succ ≤ (B₀.atlas j).value I u.succ y + δ by
      linarith only [(abs_le.mp hb).1]).trans (add_le_add_left hh _)
  split
  next hu =>
    rw [hu] at hw' hb'
    obtain ⟨a,ha,hc⟩ := preceding I ht hp hf hw hm hs hsq hw' (by decide) (i := Fin.last M)
      (by rw [finRotate_last]; rfl)
    simp only [name_tag,tagBefore,ite_true] at ha hc
    have hi : Fin.last M ≠ 0 := fun h => hm.ne' (congrArg Fin.val h)
    rcases (I.out_unit ((B₀.atlas ((finRotate m).symm j)).mark (Fin.last M) a)).1.eq_or_lt with hz|hz
    · linarith only [low I ht hp hw hk hg hx ((finRotate m).symm j) hi,hb',hc,hz]
    have hf' := read_near I ht hp hf hw hm hs ha (by decide) hi hz
    rw [name_tag] at hf'
    change _ ≤ tone ℓ A₀ I _ (Fin.last M) + δ at hf'
    linarith only [hb',hc,hf']
  next hu =>
    rcases (I.out_unit ((B₀.atlas j).mark u.castSucc w)).1.eq_or_lt with hz|hz
    · linarith only [low I ht hp hw hk hg hx j hu,hb',hz]
    have hf' := read_near I ht hp hf hw hm hs hw' (by decide) hu hz
    rw [name_tag] at hf'
    change _ ≤ tone ℓ A₀ I j u.castSucc + δ at hf'
    linarith only [hb',hf']

end Stack
end Atlas
end Mott
