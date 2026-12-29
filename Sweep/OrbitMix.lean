module

public import Sweep.OrbitAcross

/-! # Complementary boundary colours and their total mass at the reference row -/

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

omit [Fintype ι] in
theorem level_mass (hb : 0 < b) (G : ℕ → Point → Prop) (a b' : Point → ℝ)
    (h : ∀ t, 0 ≤ a t ∧ a t + b' t ≤ 1) (x : Point) (k : ℕ) :
    0 ≤ levels b G a k x ∧ levels b G a k x + levels b G b' k x ≤ 1 := by
  induction k generalizing x with
  | zero => simpa only [levels] using h x
  | succ k ih =>
    let W (f : Point → ℝ) := copyValue (standing b G k x) (levels b G f k ∘ child b x)
    have he (i) : 0 ≤ W a i ∧ W a i + W b' i ≤ 1 := by
      unfold W copyValue
      split
      · exact ih _
      split
      · exact ih _
      norm_num
    change 0 ≤ mean (W a) ∧ mean (W a) + mean (W b') ≤ 1
    unfold BoxGrid.mean
    refine ⟨div_nonneg (sum_nonneg fun i _ => (he i).1) (by positivity),?_⟩
    rw [← add_div,← sum_add_distrib,div_le_one (by positivity : 0 < (b:ℝ)^3)]
    exact (sum_le_sum (s := univ) fun i _ => (he i).2).trans_eq (by simp)

variable {T' : Finset (Port p N M)}
  (J : Current (plain T') B₀.machine P c)

def Together {D : Switches ι (Port p N M)} (I : Current (plain T) D P c)
    (J : Current (plain T') D P c) :=
  ∀ z, I.outflow z + J.outflow z = flag (Live (D.run c) P z)

theorem tone_mass (ha : Together I J) (j : Fin m) (i : Fin (M+1)) :
    0 ≤ tone ℓ A₀ I j i ∧ tone ℓ A₀ I j i + tone ℓ A₀ J j i ≤ 1 := by
  have he : (B₀.atlas j).stays (plain T') P c i = (B₀.atlas j).stays (plain T) P c i := by
    ext x
    exact ⟨fun h => ⟨h.1,unlocked⟩,fun h => ⟨h.1,unlocked⟩⟩
  unfold tone center meanLevel
  rw [he]
  exact level_mass ℓ.base_pos _ _ _ (fun x =>
    ⟨(I.out_unit _).1,(ha _).le.trans (flag_unit _).2⟩) _ _

end Stack
end Atlas
end Mott
