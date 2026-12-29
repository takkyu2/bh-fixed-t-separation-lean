module

public import Sweep.StripVoltage

/-! # A disjoint account of switch losses in each time strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)


def shareAt (b : Fin (κ+1)) (j : B.Mark) := if B.group j = b then D.drop j else 0

def stripExpense (b : Fin (κ+1)) := ∑ j, D.shareAt b j

def localBill (b : Fin (κ+1)) (H : ℕ) (s : Site L) :=
  ∑ j, vicinity H s (B.path j).y * D.shareAt b j

omit [NeZero L] in
theorem share_pos (b : Fin (κ+1)) (j : B.Mark) : 0 ≤ D.shareAt b j := by
  unfold shareAt; split
  · exact D.drop_pos _
  exact le_rfl

omit [NeZero L] in
theorem stripExpense_pos (b : Fin (κ+1)) : 0 ≤ D.stripExpense b :=
  sum_nonneg fun j _ => D.share_pos b j

omit [NeZero L] in
theorem exact_sum : ∑ b, D.stripExpense b = D.loss := by
  rw [loss_eq]
  unfold stripExpense
  rw [sum_comm]
  simp [shareAt]

theorem bill_pos (b : Fin (κ+1)) (H : ℕ) (s : Site L) : 0 ≤ D.localBill b H s :=
  sum_nonneg fun j _ => mul_nonneg (vicinity_pos _ _ _) (D.share_pos b j)

theorem bill_sum (b : Fin (κ+1)) (H : ℕ) :
    ∑ s, D.localBill b H s ≤ vicinityVolume H * D.stripExpense b := by
  rw [stripExpense,mul_sum]
  unfold localBill
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (vicinity_size _ _) (D.share_pos b j)

def nearbyLabel (E : Weeks κ l₀ m) (b : Fin (κ+1)) (H : ℕ) (δ s : Site L)
    (a : Fin ((κ+1)*p)) :=
  ∃ t, B.BlockSite E b t ∧ cushioned 2 δ t ∧ a = D.tagAt E b t ∧ separation s t + 2 ≤ 16*H

omit [Fintype τ] [DecidableEq τ] [NeZero L] in
theorem nearbyLabel.clear {D : Signal B} (ha : D.nearbyLabel E b H δ s a) :
    D.clearSite E b δ a :=
  let ⟨t,ht,hc,he,_⟩ := ha
  ⟨t,ht,hc,he⟩

theorem charged (ho : StripOrder B E α) (ha : D.nearbyLabel E b H δ s a)
    (hi : InputOf (D.service α) j (h,a)) : D.drop j ≤ D.localBill b H s := by
  obtain ⟨hm,hv⟩ := D.at_gate hi ha.clear.tag
  have hg : B.group j = b := congrArg Prod.fst hm
  obtain ⟨t,ht,_,rfl,hs⟩ := ha
  rw [tagAt,Lane.view_join] at hv
  have hl : E.slot b (B.path j).a.1 := by rw [StripOrder.loc hm]; exact ho.slot _ _
  have he : separation s (B.path j).y ≤ 16*H := by
    have he := B.input_iff.mp hv
    rw [← B.launch_dest j he.1 he.2]
    exact (sep_triangle _ t _).trans ((Nat.add_le_add_left (D.near_exit ho.frame ht hl) _).trans hs)
  calc
    _ = vicinity H s (B.path j).y * D.shareAt b j := by rw [vicinity_one he,one_mul,shareAt,ite_eq_left hg]
    _ ≤ _ := single_le_sum (f := fun j => vicinity H s (B.path j).y * D.shareAt b j)
      (fun j _ => mul_nonneg (vicinity_pos _ _ _) (D.share_pos b j)) (mem_univ j)

end Mott.Wind.Signal

