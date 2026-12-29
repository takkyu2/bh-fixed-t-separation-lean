module

public import Sweep.PaceVigil
public import Sweep.PacePrefix

/-! # A deterministic bound for every switched trajectory before closing the clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


namespace Book
variable [NeZero K] (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {l : Fin (m+1)}
  {i j : B.Mark} {π : Reel p n m} {t u : Stamp n m} {x y : Site L}
  {s : Port p n m} {a : Fin p}

variable [NeZero p] (hc : B.Framed h)


variable {U : ℕ} (ha : B.Aligned π) (c : Toss B.Mark)

variable (hu : B.boundedBands h U)

include ha in
theorem shift_prefix (t : Stamp n m) :
    let D := (B.panel ha.follows).reindex B.cal.layer
    offsetPerm (B.contacts.replace c π) t =
      offsetPerm π t * (D.stepAt (prefixBits B.micro c t.2.val) t.1 * lead (D.stepAt c) t.1.val) := by
  let σ := B.contacts.replace c π
  let f := B.flashes ha.follows c
  have he (t : Stamp n m) : offsetPerm σ t = offsetPerm π t * offsetPerm f t := by
    refine tick_induction (A := fun u => offsetPerm σ u = offsetPerm π u * offsetPerm f u)
      (by simp) ?_ t
    intro u hu ih
    rw [← advance_at σ hu,← advance_at π hu,← advance_at f hu,ih,← mul_assoc]
    rw [show σ u.1 u.2 * offsetPerm π u = _ from B.shift_at ha.follows c u,mul_assoc]
  have hf : (fun j => cascade (f j)) = ((B.panel ha.follows).reindex B.cal.layer).stepAt c :=
    funext fun l => ((B.panel ha.follows).reindex B.cal.layer).combine B.micro c l
  dsimp only
  rw [he,show offsetPerm f t = lead (f t.1) t.2.val * lead (fun j => cascade (f j)) t.1.val from rfl,hf]
  rw [show lead (f t.1) t.2.val = _ from
    ((B.panel ha.follows).reindex B.cal.layer).partial_row B.micro c t.1 t.2]

include ha hc hu

theorem band_step (b : Fin (k+1)) (t : τ) (a : Fin p) :
    separation (B.localAddr h π b a)
      (B.localAddr h π b ((B.panel ha.follows).stepAt c (b,t) a)) ≤ U := by
  obtain ⟨Q,hq,hh,ht⟩ := hu.2 b (B.localAddr h π b a)
  by_cases hn : Q (B.localAddr h π b a) ↔
      Q (B.localAddr h π b ((B.panel ha.follows).stepAt c (b,t) a))
  · exact ht _ (hn.mp hh)
  exact (edge_dist (B.vigil_flip h hc ha c b t a hq hn).2).trans hu.1

theorem address_step (t : Fin (k+1) × τ) (a : Fin p) :
    separation (B.address a) (B.address ((B.panel ha.follows).stepAt c t a)) ≤
      (k+1)*U + (U+(k+1)*U) := by
  have hv (b : Fin p) : separation (B.address b) (B.localAddr h π t.1 b) ≤ (k+1)*U :=
    (B.strip_cut h hc ha hu t.1 b).trans (Nat.mul_le_mul_right _ t.1.isLt.le)
  refine (sep_triangle _ _ _).trans (Nat.add_le_add (hv a)
    ((sep_triangle _ _ _).trans (Nat.add_le_add (B.band_step h hc ha c hu t.1 t.2 a) ?_)))
  rw [sep_symm]; exact hv _

variable [Fintype τ]

def travel (k w U : ℕ) := (w+1)*((k+1)*U + (U+(k+1)*U)) + (k+1)*U

theorem rewired_pace (t : Stamp n m) (a : Fin p) :
    separation (B.address a) (B.chart.site (markPort (B.contacts.replace c π) t a)) ≤
      travel k (Fintype.card (Fin (k+1) × τ)) U := by
  let D := B.panel ha.follows
  let E := D.reindex B.cal.layer
  let b := lead (E.stepAt c) t.1.val a
  let w := prefixBits B.micro c t.2.val
  have hs := fun c => B.address_step h hc ha c hu
  have h₁ := D.prefix_price c B.cal.layer B.address hs t.1 a
  have h₂ := D.one_layer w B.cal.layer B.address hs t.1 b
  have he : markPort (B.contacts.replace c π) t a = markPort π t (E.stepAt w t.1 b) := by
    rw [markPort,markPort,B.shift_prefix ha c]
    rfl
  rw [he,travel,Nat.succ_mul (Fintype.card _)]
  exact (sep_triangle _ (B.address (E.stepAt w t.1 b)) _).trans (Nat.add_le_add
    ((sep_triangle _ (B.address b) _).trans (Nat.add_le_add h₁ h₂))
    (B.aligned_pace h hc ha hu _ _))

open Wind.Resolvent

theorem actual_pace (x : activeFilm B) :
    separation (B.address (pathLabel B π c x)) (B.chart.site x) ≤
      travel k (Fintype.card (Fin (k+1) × τ)) U := by
  have hf := B.rewired_pace h hc ha c hu x.val.1 (pathLabel B π c x)
  rwa [show markPort (B.contacts.replace c π) x.val.1 (pathLabel B π c x) = x.val by
    simp [markPort,pathLabel,past]] at hf

end Book
end Mott
