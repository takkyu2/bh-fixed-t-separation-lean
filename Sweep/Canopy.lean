module

public import Sweep.CylinderSlice

/-! # Failure of a spatial chain after all times fit in one cell -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Cylinder
set_option synthInstance.maxSize 512

open BoxGrid
variable {Ω κ : Type} {b c d k n r R H a m : ℕ}
  {x y z X Y Z : Node} {U V W : Finset Node}
  {P : Weighted Ω} {D θ ε : ℝ} {test : Ω → Node → Prop}


variable {o X₀ : Point} {q : Ω → Fin m → Point → Prop}

def fallen (b d : ℕ) (o : Point) (test : Ω → Node → Prop) (k : ℕ)
    (X : Point) (ω : Ω) := ¬chain b d o (test ω) k (0,X)

theorem fallen_step (hb : 0 < b) (hk : k < d) (ω : Ω)
    (h : fallen b d o test k X₀ ω) :
    ¬intact b (test ω) k (0,X₀) ∨ fallen b d o test (k+1) (parent b X₀) ω := by
  refine or_iff_not_imp_left.mpr fun hs hp => h ?_
  exact chain.down hp hb hk (by simp [up]) (by_contra hs)

theorem Scarcity.roof (h : Scarcity b n 1 P test D θ) (d : ℕ) (o : Point) :
    P.event (fun ω => ¬canopy b d n o (test ω)) ≤ upperLoss b d n D θ := by
  refine (P.event_union (tiles (b^(d-n)) o) (fun X ω => ¬intact b (test ω) n (0,X))
    (fun ω _ hw => by unfold canopy at hw; push Not at hw; exact hw)).trans ?_
  refine (sum_le_sum (fun X _ => h.one le_rfl (0,X))).trans_eq ?_
  rw [sum_const,tiles_card,nsmul_eq_mul]; rfl

theorem Scarcity.drop (h : Scarcity b n 1 P (fun ω => pad (q ω)) D θ)
    (hs : θ ≤ 1/2) (hm : m ≤ b^n) (hn : n ≤ d) (hk : k ≤ n)
    (hx : X₀ ∈ tiles (b^(d-k)) o) :
    P.event (fallen b d o (fun ω => pad (q ω)) k X₀) ≤ upperLoss b d n D θ + 2*D*θ^(2^k) := by
  induction hk using Nat.decreasingInduction generalizing X₀ with
  | self =>
    have ht := h.roof d o
    refine le_trans (P.event_mono (B := fun ω => ¬canopy b d n o (pad (q ω)))
      (fun _ _ hd hg => hd (hg.chain h.positive hm le_rfl hn hx))) ?_
    exact ht.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two h.scale)
      (pow_nonneg h.rate _)))
  | of_succ k hk ih =>
    have hk' := hk.trans_le hn
    have hl := ih (parent_node h.positive hk' hx)
    have hh := P.event_or (fun ω => ¬intact b (pad (q ω)) k (0,X₀))
      (fallen b d o (fun ω => pad (q ω)) (k+1) (parent b X₀))
    refine (P.event_mono (fun ω _ => fallen_step h.positive hk' ω)).trans
      (hh.trans ((add_le_add (h.one hk.le _) hl).trans ?_))
    linarith only [mul_le_mul_of_nonneg_left (spike h.rate hs k) h.scale]

theorem average_at_zero (hp : P.total = 1)
    (h : ∀ r, Scarcity b n r P test D θ) (hk : k ≤ n) (V : Finset Point) :
    P.eval (fun ω => ∑ X ∈ V, flag (¬intact b (test ω) k (0,X))) ≤
      2*D + 2*V.card*θ^(2^k) := by
  have hi : Function.Injective (Prod.mk (0:ℕ) : Point → Node) :=
    fun _ _ he => congrArg Prod.snd he
  have he := advance_average hp h hk (V.image (Prod.mk 0))
  rw [card_image_of_injective _ hi] at he
  simp only [sum_image hi.injOn] at he
  exact he

end Mott.Cylinder
