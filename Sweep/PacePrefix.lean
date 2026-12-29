module

public import Sweep.LaneStart

/-! # Partial physical layers incur at most one switch per calendar entry -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Stage
set_option synthInstance.maxSize 512

variable {τ ι : Type} {p n m L U : ℕ} (D : Stage ι τ p) (time : ι → Fin (n+1))
  (c : Toss ι)


theorem partial_row (t : τ) (i : Fin (n+1)) :
    lead (fun k => D.stepAt (pulse time c k) t) i.val = D.stepAt (prefixBits time c i.val) t := by
  let π := fun k => D.stepAt (pulse time c k) t
  have he (k : Fin (n+1)) : lead π k.val = D.stepAt (prefixBits time c k.val) t := by
    induction k using Fin.induction with
    | zero =>
      rw [Fin.val_zero,lead_zero]
      ext a : 1
      have h := D.inactive (prefixBits time c 0) (t,a) (fun _ _ => by simp [prefixBits])
        (fun _ _ => by simp [prefixBits])
      exact congrArg Prod.snd h.symm
    | succ k ih =>
      rw [lead_succ,ih,show k.succ.val = k.castSucc.val+1 from rfl,prefix_succ]
      ext a : 1
      rw [D.step_xor]; rfl
  exact he i

variable [Fintype τ] (e : τ ↪ Fin (m+1)) (s : Fin p → Site L)
  (hh : ∀ w x a, separation (s a) (s (D.stepAt w x a)) ≤ U)

include hh

omit [Fintype τ] in
theorem one_layer (l : Fin (m+1)) (a : Fin p) :
    separation (s a) (s ((D.reindex e).stepAt c l a)) ≤ U := by
  by_cases h : ∃ x, e x = l
  · obtain ⟨x,rfl⟩ := h
    rw [reindex_apply]
    exact hh _ _ _
  rw [reindex_idle _ _ _ _ (fun x h' => h ⟨x,h'.symm⟩),Perm.one_apply,sep_self]
  exact Nat.zero_le _

theorem prefix_price (l : Fin (m+1)) (a : Fin p) :
    separation (s a) (s (lead ((D.reindex e).stepAt c) l.val a)) ≤ Fintype.card τ * U := by
  let T := fun j : Fin (m+1) => univ.filter fun x => e x < j
  suffices separation (s a) (s (lead ((D.reindex e).stepAt c) l.val a)) ≤ #(T l) * U from
    this.trans (Nat.mul_le_mul_right _ (card_le_univ _))
  induction l using Fin.induction with
  | zero => simp [sep_self]
  | succ i ih =>
    have ht : T i.castSucc ⊆ T i.succ := fun _ hx =>
      mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 (Fin.castSucc_lt_succ)⟩
    rw [lead_succ,Perm.mul_apply]
    by_cases h : ∃ x, e x = i.castSucc
    · obtain ⟨x,hx⟩ := h
      have hh' : #(T i.castSucc) < #(T i.succ) := by
        apply card_lt_card
        exact ⟨ht,fun he => (lt_irrefl _) (hx ▸ (mem_filter.mp (he
          (mem_filter.mpr ⟨mem_univ x,by rw [hx]; exact Fin.castSucc_lt_succ⟩))).2)⟩
      refine (sep_triangle _ (s (lead ((D.reindex e).stepAt c) i.castSucc.val a)) _).trans
        ((Nat.add_le_add ih (D.one_layer c e s hh _ _)).trans ?_)
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hh'
    rw [reindex_idle _ _ _ _ (fun x h' => h ⟨x,h'.symm⟩),Perm.one_apply]
    exact ih.trans (Nat.mul_le_mul_right _ (card_le_card ht))

end Mott.Stage
