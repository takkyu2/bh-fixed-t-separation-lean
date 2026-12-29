module

public import Sweep.TimeRoot
public import Sweep.Weeks

/-! # Ordered products stopped at a prescribed cut -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {ι τ : Type} {p k N M l₀ n m d L K : ℕ}

namespace Lane

theorem lead_mask (f : Fin n → Wiring p) (j : ℕ) :
    lead f j = cascade (fun i => if i.val < j then f i else 1) := by
  induction n generalizing j with
  | zero => simp [lead,cascade]
  | succ n ih =>
    cases j with
    | zero => simp [cascade]
    | succ j =>
      have he := ih (f ∘ Fin.succ) j
      unfold lead cascade at *
      simp only [List.ofFn_succ,List.take_succ_cons,List.reverse_cons,List.prod_append,
        List.prod_singleton,Fin.val_zero,Nat.zero_lt_succ,ite_true,Fin.val_succ,Nat.succ_lt_succ_iff]
      exact congrArg (· * f 0) he

theorem mask_order (D : Stage ι τ p) (c : Toss ι) (e : τ ↪ Fin m)
    (a : Fin n ≃ τ) (ha : StrictMono (fun i => e (a i))) (j : ℕ) :
    lead ((D.reindex e).stepAt c) j =
      cascade (fun i => if (e (a i)).val < j then D.stepAt c (a i) else 1) := by
  rw [lead_mask,cascade_subset _ ha _ (fun i hi => by
    rw [D.reindex_idle c e i (by intro t; obtain ⟨k,rfl⟩ := a.surjective t; exact hi k)]
    split <;> rfl)]
  exact congrArg cascade (funext fun i => by simp only [Function.comp_apply,D.reindex_apply])

theorem cut_lead (h : Weeks k l₀ m) (D : Stage ι (Fin (k+1) × τ) p) (α : Stamp N M ≃ τ)
    (c : Toss ι) (E : Calendar τ l₀ d)
    (ha : StrictMono (fun i => E.layer (α (finProdFinEquiv.symm i)))) (b : Fin (k+1)) :
    lead ((D.reindex (h.book E).layer).stepAt c) (h.time b 0).val =
      lead (fun i => turn (batch D α c i)) b.val := by
  rw [mask_order D c _ _ (h.ordered E α ha),lead_mask]
  let w := fun i : Fin (k+1) => fun y : Fin ((M+1)*(N+1)) =>
    if i.val < b.val then D.stepAt c (i,α (finProdFinEquiv.symm y)) else 1
  refine Eq.trans ?_ ((flat_cascade w).trans ?_)
  · apply congrArg cascade
    funext j
    obtain ⟨⟨i,x⟩,rfl⟩ := finProdFinEquiv.surjective j
    simp only [order,trans_apply,symm_apply_apply,prodCongr_apply,w]
    have he : ∀ t, (h.time i (E.layer t)).val < (h.time b 0).val ↔ i.val < b.val := by
      intro t
      constructor
      · intro ht
        by_contra! hn
        have := Nat.mul_le_mul_right (l₀+1) hn
        simp only [Weeks.val,Fin.val_zero] at ht
        omega
      exact fun hi => h.earlier hi (h.at_time _ _) (h.at_time _ _)
    exact if_congr (he _) rfl rfl
  apply congrArg cascade
  funext i
  by_cases hi : i.val < b.val
  · simp only [w,hi,ite_true]
    exact flat_cascade (batch D α c i)
  simp only [w,hi,ite_false]
  simp [cascade]

end Lane
end Mott

