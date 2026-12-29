module

public import Sweep.Lane

/-! # The ordered product on each tagged copy and the exact physical period -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {ι τ : Type} {p k N M m : ℕ}

namespace Lane


theorem cascade_lift {q n : ℕ} {f : Fin n → Wiring q} {g : Fin n → Wiring p}
    (u : Fin p → Fin q) (h : ∀ i a, f i (u a) = u (g i a)) (a : Fin p) :
    cascade f (u a) = u (cascade g a) := by
  induction n generalizing a with
  | zero => simp [cascade]
  | succ n ih =>
    rw [cascade,cascade,List.ofFn_succ,List.ofFn_succ,List.reverse_cons,List.reverse_cons,
      List.prod_append,List.prod_append,List.prod_singleton,List.prod_singleton,Perm.mul_apply,
      Perm.mul_apply,h]
    exact ih (f := f ∘ Fin.succ) (g := g ∘ Fin.succ) (fun i => h _) _

def batch (D : Stage ι (Fin (k+1) × τ) p) (α : Stamp N M ≃ τ)
    (c : Toss ι) (i : Fin (k+1)) : Reel p N M :=
  fun j l => D.stepAt c (i,α (j,l))

theorem level_turn (D : Stage ι (Fin (k+1) × τ) p) (α : Stamp N M ≃ τ)
    (c : Toss ι) (i : Fin (k+1)) (a : Fin p) :
    turn ((level D α).reel c) (join i a) = join i (turn (batch D α c i) a) :=
  cascade_lift (join i) (fun j => cascade_lift (join i)
    (fun l => level_step D α c i (j,l))) a

def outer (ξ : Wiring p) (w : Fin (k+1) → Wiring p) : Reel p 0 k :=
  fun i l => seamOnly 0 k ξ i l * w i

theorem outer_period (ξ : Wiring p) (w : Fin (k+1) → Wiring p) : turn (outer ξ w) = ξ * cascade w := by
  unfold outer
  rw [seam_turn (fun i _ => w i)]
  simp [turn]

def enter (N M : ℕ) (z : Port p 0 k) : Port ((k+1)*p) N M :=
  ((0,0),join z.1.1 z.2)

variable [DecidableEq ι] (D : Stage ι (Fin (k+1) × τ) p)
  (α : Stamp N M ≃ τ) (c : Toss ι) (ξ : Wiring p)

def vehicle := ((level D α).machine (next k ξ)).run c

def tours := dial (outer ξ (fun i => turn (batch D α c i)))

theorem launch (z : Port p 0 k) :
    (vehicle D α c ξ ^ ((M+1)*(N+1))) (enter N M z) = enter N M (tours D α c ξ z) := by
  rcases z with ⟨⟨i,l⟩,a⟩
  have hl : l = Fin.last 0 := Fin.ext (by omega)
  subst l
  change (((level D α).machine (next k ξ)).run c ^ _) (sectionAt (0,0) (join i a)) = _
  rw [Stage.machine_turn,Perm.mul_apply,level_turn,next_apply,tours,dial_apply,tick_edge]
  simp [enter,outer,seamOnly,terminal,move,sectionAt]
  split <;> rfl

theorem repeat_launch (a : Fin p) (r : ℕ) :
    (vehicle D α c ξ ^ (r*((M+1)*(N+1)))) (initial k N M a) =
      enter N M ((tours D α c ξ ^ r) (sectionAt (0,0) a)) := by
  induction r with
  | zero => simp; rfl
  | succ r ih =>
    rw [Nat.succ_mul r ((M+1)*(N+1)),Nat.add_comm (r*_),pow_add,Perm.mul_apply,ih,launch,pow_succ',Perm.mul_apply]

theorem return_label (a : Fin p) :
    (vehicle D α c ξ ^ Atlas.Stack.week (k+1) N M) (initial k N M a) =
      initial k N M ((ξ * cascade (fun i => turn (batch D α c i))) a) := by
  rw [Atlas.Stack.week,repeat_launch,tours]
  have ht := dial_turn (outer ξ (fun i => turn (batch D α c i))) a
  rw [Nat.mul_one,outer_period] at ht
  rw [ht]; rfl

end Lane
end Mott
