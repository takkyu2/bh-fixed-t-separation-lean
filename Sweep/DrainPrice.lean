module

public import Sweep.DrainDebris

/-! # Deterministic price for the exposed component in the common norm -/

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


def centerAfter (s : α → Site L) (Q m : ℕ) (P : Finset α) (x : α)
    (q : α → ℝ) (H : Switches ι α) (B : Finset α) :=
  drain q (chamber H s Q m (P.erase x) B)

def openPrice (α : Type) [Fintype α] (L Q m : ℕ) (R : ℝ) :=
  3*Fintype.card α + 2*debris α Q m + 3*R^2*(Q:ℝ)^2*(L:ℝ)^3

theorem openPrice_pos (L Q m : ℕ) (R : ℝ) : 0 ≤ openPrice α L Q m R := by
  have := debris_pos (α := α) Q m; unfold openPrice; positivity

def fixedPrice (G : TestSet α) (P : Finset α) (x : α) (c : Toss ι) (L Q m : ℕ) (R : ℝ) :=
  openPrice α L Q m R + 4*G.mass (mesh (D.run c) P) + 4*G.score (D.run c) P x

omit [Fintype ι] in
theorem fixedPrice_pos (G : TestSet α) (P : Finset α) (x : α) (c : Toss ι) (L Q m : ℕ) (R : ℝ) :
    0 ≤ fixedPrice D G P x c L Q m R :=
  add_nonneg (add_nonneg (openPrice_pos _ _ _ _) (mul_nonneg (by norm_num) (G.nonneg _)))
    (mul_nonneg (by norm_num) (G.score_pos _ _ _))

omit [Fintype ι] in
theorem component_price (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L)
    (hs : Crowded s Q) (hQ : 1 ≤ Q) (hx : x ∈ P) (he : remnant D P x c = B)
    (hc : corePart (reconnect D P x c) m B = C) (j : Axis) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (R : ℝ) :
    let G := quartModes s q₃ R j hδ
    3*#C + G.mass C + 3*R^2*(Q:ℝ)^2*(L:ℝ)^3 ≤ fixedPrice D G P x c L Q m R := by
  intro G
  have h₁ : G.mass (B \ C) ≤ debris α Q m := hc ▸ short_remnant D hf hl hs hQ hx he j hδ hδ' R
  have hb : C ⊆ B := hc ▸ core_subset _ _ _
  obtain ⟨hh,hd⟩ := remnant_parts D hx c
  rw [he] at hh hd
  have ha : G.mass B ≤ 2 * G.mass (mesh (D.run c) P) + 2 * G.score (D.run c) P x := by
    rw [← hh]
    simpa only [union_sdiff_cancel_right hd,TestSet.score] using G.sdiff_le (B := B ∪ shard (D.run c) P x)
      (C := shard (D.run c) P x) subset_union_right
  have ht := G.sdiff_le (C := B \ C) (B := B) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hb] at ht
  unfold fixedPrice openPrice
  linarith only [ha,ht,h₁,show (#C:ℝ) ≤ Fintype.card α by exact_mod_cast card_le_univ C]

theorem energy_price (hb : D.Built) (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L)
    (hs : Crowded s Q) (hQ : 1 ≤ Q) (hx : x ∈ P) (c : Toss ι)
    (j : Axis) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 0 < R) (hL : R ≤ L) :
    let G := quartModes s q₃ R j hδ
    G.weigh (fun p => afterEnergy D P x c (centerAfter s Q m P x p)) ≤
      drainCost Q R δ * fixedPrice D G P x c L Q m R := by
  let H := reconnect D P x c
  let B := remnant D P x c
  let C := corePart H m B
  have hn : ∀ i z, |q₃ i z| ≤ 1 := fun i z => (hf.2 i c z).1
  have hw := chamber_energy H (s := s) (redirect_built D hb _) (c := c) (P := P.erase x) (B := B) rfl
    hn hR hL j hδ Q m
  have he := component_price D hf hl hs hQ hx (c := c) rfl rfl j hδ hδ' R
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ (drainCost_pos hR hδ _))
  dsimp only at he
  rw [add_assoc] at he
  exact (add_le_add le_rfl (quart_full hs hn R j hδ C)).trans he

end Mott.Wind.Resolvent
