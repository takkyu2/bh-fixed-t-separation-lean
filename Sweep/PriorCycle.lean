module

public import Sweep.BackToFilm

/-! # The exact prefix product at any observed switch layer -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {ι τ : Type} {p k N M l₀ n m d L K : ℕ}

namespace Lane

def indexAt (b : Fin (k+1)) (t : Stamp N M) : Fin ((k+1)*((M+1)*(N+1))) :=
  finProdFinEquiv (b,finProdFinEquiv t)

theorem ordered_at (α : Stamp N M ≃ τ) (b : Fin (k+1)) (t : Stamp N M) :
    order k α (indexAt b t) = (b,α t) := by simp [order,indexAt]

theorem index_val (b : Fin (k+1)) (t : Stamp N M) :
    (indexAt b t).val = serial t + ((M+1)*(N+1))*b.val := rfl

variable (D : Stage ι (Fin (k+1) × τ) p) (α : Stamp N M ≃ τ)
  (c : Toss ι) (e : Fin (k+1) × τ ↪ Fin m)
  (ho : StrictMono (fun i => e (order k α i)))

def prior (b : Fin (k+1)) (t : Stamp N M) :=
  lead ((D.reindex e).stepAt c) (e (b,α t)).val

include ho
theorem before_at (b : Fin (k+1)) (t : Stamp N M) :
    prior D α c e b t =
      lead (fun i => D.stepAt c (order k α i)) (indexAt b t).val := by
  rw [prior,mask_order D c e _ ho,lead_mask]
  apply congrArg cascade
  funext i
  have hh := ho.lt_iff_lt (a := i) (b := indexAt b t)
  rw [ordered_at] at hh
  exact if_congr hh rfl rfl

theorem prior_tick (b : Fin (k+1)) {t : Stamp N M} (ht : t ≠ terminal N M) :
    prior D α c e b (tick N M t) =
      D.stepAt c (b,α t) * prior D α c e b t := by
  rw [before_at D α c e ho,before_at D α c e ho,
    show (indexAt b (tick N M t)).val = (indexAt b t).val+1 by
      rw [index_val,index_val,serial_tick ht]; omega,lead_step,ordered_at]

theorem prior_start (b : Fin (k+1)) :
    prior D α c e b (0,0) = lead (fun i => turn (batch D α c i)) b.val := by
  rw [before_at D α c e ho,lead_mask,lead_mask]
  let w := fun i : Fin (k+1) => fun y : Fin ((M+1)*(N+1)) =>
    if i.val < b.val then D.stepAt c (i,α (finProdFinEquiv.symm y)) else 1
  refine Eq.trans ?_ ((flat_cascade w).trans ?_)
  · apply congrArg cascade
    funext j
    obtain ⟨⟨i,x⟩,rfl⟩ := finProdFinEquiv.surjective j
    simp only [order,trans_apply,symm_apply_apply,prodCongr_apply,w,index_val,serial_zero,zero_add]
    have he : x.val + ((M+1)*(N+1))*i.val < ((M+1)*(N+1))*b.val ↔ i.val < b.val := by
      constructor
      · intro ht
        by_contra! hn
        have := Nat.mul_le_mul_left ((M+1)*(N+1)) hn
        omega
      intro hi
      have hh := Nat.mul_le_mul_left ((M+1)*(N+1)) (show i.val+1 ≤ b.val from hi)
      rw [Nat.mul_succ] at hh
      omega
    exact if_congr he rfl rfl
  apply congrArg cascade
  funext i
  by_cases hi : i.val < b.val
  · simp only [w,hi,ite_true]
    exact flat_cascade (batch D α c i)
  simp only [w,hi,ite_false]
  simp [cascade]

theorem prior_cycle [DecidableEq ι] (ξ : Wiring p) (a : Fin p) (b : Fin (k+1)) (t : Stamp N M) :
    (vehicle D α c ξ).SameCycle (initial k N M a) (t,join b (prior D α c e b t a)) := by
  refine tick_induction (A := fun t => (vehicle D α c ξ).SameCycle (initial k N M a)
    (t,join b (prior D α c e b t a))) ?_ ?_ t
  · rw [prior_start D α c e ho]; exact first_row _ _ _ _ _ _
  intro u hu ih
  have hv := Perm.sameCycle_apply_right.mpr ih
  let G := level D α
  change (vehicle D α c ξ).SameCycle _ (dial (seamOnly N M (next k ξ))
    (G.flip c (u,join b (prior D α c e b u a)))) at hv
  rw [← G.step_apply,level_step] at hv
  obtain ⟨j,l⟩ := u
  rw [dial_apply,seamOnly,ite_eq_right hu,Perm.one_apply] at hv
  rw [prior_tick D α c e ho b hu,Perm.mul_apply]
  exact hv

end Lane
end Mott

