module

public import Sweep.StackEarly

/-! # Attaching the time-strip number to the wire of a physical switch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {ι τ : Type} {p k N M m : ℕ}

namespace Lane


def join (i : Fin (k+1)) (a : Fin p) : Fin ((k+1)*p) := finProdFinEquiv (i,a)
def view (u : Fin ((k+1)*p)) : Fin (k+1) × Fin p := finProdFinEquiv.symm u

@[simp] theorem view_join (i : Fin (k+1)) (a : Fin p) : view (join i a) = (i,a) :=
  finProdFinEquiv.symm_apply_apply _

@[simp] theorem join_view (u : Fin ((k+1)*p)) : join (view u).1 (view u).2 = u :=
  finProdFinEquiv.apply_symm_apply _

theorem eq_join {i j : Fin (k+1)} {a b : Fin p} :
    join i a = join j b ↔ i = j ∧ a = b := by simp [join]

def initial (k N M : ℕ) : Fin p ↪ Port ((k+1)*p) N M where
  toFun a := ((0,0),join (0 : Fin (k+1)) a)
  inj' _ _ h := (eq_join.mp (congrArg Prod.snd h)).2

def recode : ((Fin (k+1) × τ) × Fin p) ↪ (τ × Fin ((k+1)*p)) where
  toFun z := (z.1.2,join z.1.1 z.2)
  inj' := by
    rintro ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩ h
    simp only [Prod.mk.injEq,eq_join] at h ⊢
    exact ⟨⟨h.2.1,h.1⟩,h.2.2⟩

def fold (D : Stage ι (Fin (k+1) × τ) p) : Stage ι τ ((k+1)*p) where
  toPairs := D.toPairs.lift recode
  together i := congrArg Prod.snd (D.together i)

def move (ξ : Wiring p) (i : Fin (k+1)) : Wiring p := if i = Fin.last k then ξ else 1

def next (k : ℕ) (ξ : Wiring p) : Wiring ((k+1)*p) where
  toFun u := join (finRotate _ (view u).1) (move ξ (view u).1 (view u).2)
  invFun u :=
    let j := (finRotate _).symm (view u).1
    join j ((move ξ j).symm (view u).2)
  left_inv u := by simp
  right_inv u := by simp

@[simp] theorem next_apply (ξ : Wiring p) (i : Fin (k+1)) (a : Fin p) :
    next k ξ (join i a) = join (finRotate _ i) (move ξ i a) := by simp [next]

def level (D : Stage ι (Fin (k+1) × τ) p) (α : Stamp N M ≃ τ) :=
  (fold D).reindex α.symm.toEmbedding

variable (D : Stage ι (Fin (k+1) × τ) p) (α : Stamp N M ≃ τ) (c : Toss ι)

theorem fold_step (i : Fin (k+1)) (t : τ) (a : Fin p) :
    (fold D).stepAt c t (join i a) = join i (D.stepAt c (i,t) a) := by
  have he := D.lift_flip recode c ((i,t),a)
  rw [← D.step_apply] at he
  exact congrArg Prod.snd he

theorem level_step (i : Fin (k+1)) (t : Stamp N M) (a : Fin p) :
    (level D α).stepAt c t (join i a) = join i (D.stepAt c (i,α t) a) := by
  rw [level,Stage.index_step,fold_step]

end Lane
end Mott
