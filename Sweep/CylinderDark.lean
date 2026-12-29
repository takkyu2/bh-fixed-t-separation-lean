module

public import Sweep.Witnesses

/-! # A common dark event on the whole time cylinder -/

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


variable [Fintype ι] (h : Duplex B₀ B₁ e ℓ A₀ C S ε P)

def Dusk (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) :=
  Cylinder.pad (fun j => (B₀.atlas j).open_darkTest ℓ (ℓ.useful (A₀ j)) P c)

def acceptedSet (ℓ : Layout H) (A₀ : Fin m → Point → Prop) (V : Finset Node) :=
  ∀ j : Fin m, ∀ X ∈ Cylinder.column V j.val, ℓ.useful (A₀ j) X

include h

theorem Duplex.chosen (hv : Scatter ℓ.b ℓ.n 1 V) (hs : Cylinder.Apart m V)
    (hx : acceptedSet ℓ A₀ V) (g : Selections m M H ℓ.B ℓ.K V) :
    B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) (B₀.witness g) := by
  intro j
  rw [witness_part]
  exact open_subjects_trial (g j) (hv.thin _) h.costs.spatial (hs.spatial _)
    (hx j) (fun X hX => (h.front j).sound X (hx j X hX))

theorem Duplex.dark [NeZero m] (hv : Scatter ℓ.b ℓ.n 1 V) (hs : Cylinder.Apart m V) :
    (fair ι).law.event (absent (B₀.Dusk ℓ A₀ P) V) ≤ (ε^32768)^V.card := by
  have he := h.costs.positive
  have hle : ε ≤ 1 := by linarith [h.costs.small]
  by_cases hx : acceptedSet ℓ A₀ V
  swap
  · rw [event_none (fun c h' => hx fun j X hX =>
      by_contra fun hn => h' _ (Cylinder.mem_column.mp hX) (pad_at.mpr fun h₀ => (hn h₀).elim))]
    positivity
  have ht (j : Fin m) (X) (hX : X ∈ Cylinder.column V j.val) := (h.front j).sound X (hx j X hX)
  let event := fun (g : Selections m M H ℓ.B ℓ.K V) (c : Toss ι) =>
    InStrip (B₀.witness g) ∧ ∀ z ∈ B₀.witness g, ¬ Live (B₀.machine.run c) P z
  have hp (g) : (fair ι).law.event (event g) ≤ ε^(ℓ.K/2*V.card) := by
    by_cases hi : InStrip (B₀.witness g)
    swap
    · rw [event_none (fun _ hh => hi hh.1)]; positivity
    refine ((fair ι).law.event_mono (fun _ _ hh => hh.2)).trans
      ((h.avoid (h.chosen hv hs hx g) hi).trans ?_)
    apply pow_le_pow_of_le_one he.le hle
    rw [witness_card g hs.range ht,Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_right_comm]
    exact (Nat.mul_le_mul_right V.card (Nat.div_mul_le_self _ _)).trans
      (by rw [Nat.mul_comm]; omega)
  refine ((fair ι).law.event_union univ event (fun c _ hc => by
    obtain ⟨g,hg⟩ := witness_of_absent hc; exact ⟨g,mem_univ _,hg⟩)).trans
      ((sum_le_sum (fun g _ => hp g)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,pow_mul]
  have hc := selections_card (B := ℓ.B) (M := M) (H := H) (K := ℓ.K) hs.range
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) ?_
  rw [Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h.front 0).crowded _

end Stack
end Atlas
end Mott
