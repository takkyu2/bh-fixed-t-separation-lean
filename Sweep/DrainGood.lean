module

public import Sweep.DrainArcs

/-! # The comparison and length events needed after one exposure -/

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

variable {ρ : ℝ} {F : ℕ}


def openGood (s : α → Site L) (Q m : ℕ) (P : Finset α) (c : Toss ι) :=
  ∀ x ∈ P,
            let H := reconnect D P x c
            let C := corePart H m (remnant D P x c)
            C = ∅ ∨ ∃ b, Compare (live H C c) (place s C) b Q

def openings (s : α → Site L) (Q m F : ℕ) (P : Finset α) (c : Toss ι) :=
  ordinary (D.run c) P F ∧ openGood D s Q m P c

omit [NeZero L] in
theorem center_event (hx : x ∈ P) (he : remnant D P x c = B)
    (hc : corePart (reconnect D P x c) m B = C) (ho : openGood D s Q m P c)
    (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ) (hQ : 1 ≤ Q) :
    chamber (reconnect D P x c) s Q m (P.erase x) B = C ∧ (C = ∅ ∨ (F:ℝ) ≤ ρ*#C) := by
  have ht := ho x hx
  dsimp only at ht
  subst B C
  rcases ht with h|⟨b,hg⟩
  · exact ⟨(chamber_empty _ _ _ _ h).trans h.symm,.inl h⟩
  refine ⟨chamber_good _ (c := c) rfl rfl hg,.inr ?_⟩
  have hh := hρ.trans (mul_le_mul_of_nonneg_left (chamber_count _ hg) hp)
  rw [mul_left_comm ρ,mul_comm (F:ℝ)] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast (show 0 < Q from hQ))

theorem center_price (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L)
    (hs : Crowded s Q) (hQ : 1 ≤ Q) (hx : x ∈ P) (ho : openings D s Q m F P c)
    (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ)
    (j : Axis) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (R : ℝ) :
    let G := quartModes s q₃ R j hδ
    let H := reconnect D P x c
    G.weigh (arcPower (H.run c) (P.erase x)) ≤
      2 * G.weigh (fun p => afterCharge D P x c (centerAfter s Q m P x p)) +
      2*ρ*fixedPrice D G P x c L Q m R + Fintype.card α * (48019 * (m:ℝ)) := by
  intro G H
  let B := remnant D P x c
  let C := corePart H m B
  have hg : G.cap := TestSet.cap_modes s (fun i z => (hf.2 i c z).1) R j hδ hδ'
  obtain ⟨hh,hc⟩ := center_event D hx rfl rfl ho.2 hρ hp hQ
  have ht := drain_all H G hg (c := c) (P := P.erase x) (B := B) rfl
    (C := C) rfl (remnant_short D hx ho.1) hc hp
  have hv := component_price D hf hl hs hQ hx (c := c) rfl rfl j hδ hδ' R
  have hw : G.mass C ≤ fixedPrice D G P x c L Q m R :=
    le_trans ((le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 3*#C)).trans
      (le_add_of_nonneg_right (by positivity))) hv
  refine ht.trans (add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left hw (by positivity)))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)))
  simp only [afterCharge,centerAfter,hh]
  exact le_rfl

end Mott.Wind.Resolvent
