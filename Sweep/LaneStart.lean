module

public import Sweep.Stopped
public import Sweep.Framed

/-! # Label transport from the physical initial cut to each strip entrance -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {ι τ : Type} {p k N M l₀ n m d L K : ℕ}

namespace Lane

theorem first_row [DecidableEq ι] (D : Stage ι (Fin (k+1) × τ) p) (α : Stamp N M ≃ τ)
    (c : Toss ι) (ξ : Wiring p) (a : Fin p) (b : Fin (k+1)) :
    (vehicle D α c ξ).SameCycle (initial k N M a)
      ((0,0),join b (lead (fun i => turn (batch D α c i)) b.val a)) := by
  induction b using Fin.induction with
  | zero => rw [Fin.val_zero,lead_zero,Perm.one_apply]; exact .rfl
  | succ b ih =>
    let f := fun i => turn (batch D α c i)
    let v := lead f b.castSucc.val a
    have he : (vehicle D α c ξ).SameCycle (initial k N M a)
        ((vehicle D α c ξ ^ ((M+1)*(N+1))) (enter N M ((b.castSucc,0),v))) :=
      Perm.sameCycle_pow_right.mpr ih
    rw [launch,tours,dial_apply] at he
    have ht : tick 0 k (b.castSucc,0) = (b.succ,0) := by
      change tick 0 k (b.castSucc,Fin.last 0) = _
      rw [tick_edge,rotate_mid]
    rw [ht,outer,Perm.mul_apply,seamOnly,ite_eq_right (by simp [terminal]),Perm.one_apply] at he
    rw [lead_succ,Perm.mul_apply]
    exact he

end Lane

namespace Book
variable [NeZero K] [NeZero p] (B : Book (Fin (k+1) × τ) L K n m p d)
  {π : Reel p n m} (hπ : B.chart.Follows π) (c : Toss B.Mark)

include hπ in
theorem shift_at (t : Stamp n m) :
    (B.contacts.replace c π) t.1 t.2 * offsetPerm π t =
      π t.1 t.2 * offsetPerm π t * B.flashes hπ c t.1 t.2 := by
  ext a : 1
  simp only [Perm.mul_apply]
  apply congrArg (π t.1 t.2)
  have he := congrArg Prod.snd (B.tag_flip hπ c (markPort π t a))
  let s := B.contacts.flip c (markPort π t a)
  have ht : s.1 = t := B.contacts.stamp c (markPort π t a)
  have hp : past π (markPort π t a) = a := by simp [past,markPort]
  change past π s = ((B.panel hπ).reindex B.cal.layer).stepAt (pulse B.micro c t.2)
    t.1 (past π (markPort π t a)) at he
  rw [hp,past,ht] at he
  exact (offsetPerm π t).symm_apply_eq.mp he


theorem offset_layer (l : Fin (m+1)) :
    offsetPerm (B.contacts.replace c π) (l,0) = offsetPerm π (l,0) *
      lead (((B.panel hπ).reindex B.cal.layer).stepAt c) l.val := by
  let σ := B.contacts.replace c π
  let f := B.flashes hπ c
  have he (t : Stamp n m) : offsetPerm σ t = offsetPerm π t * offsetPerm f t := by
    refine tick_induction (A := fun u => offsetPerm σ u = offsetPerm π u * offsetPerm f u)
      (by simp) ?_ t
    intro u hu ih
    rw [← advance_at σ hu,← advance_at π hu,← advance_at f hu,ih,← mul_assoc]
    rw [show σ u.1 u.2 * offsetPerm π u = _ from B.shift_at hπ c u,mul_assoc]
  rw [he]
  have hf : (fun j => cascade (f j)) = ((B.panel hπ).reindex B.cal.layer).stepAt c :=
    funext fun l => ((B.panel hπ).reindex B.cal.layer).combine B.micro c l
  congr 1
  rw [offsetPerm,Fin.val_zero,lead_zero,one_mul,hf]

variable [DecidableEq τ] (h : Weeks k l₀ m) (α : Stamp N M ≃ τ)
  {D : Calendar τ l₀ d}

theorem first_row (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (a : Fin p) (b : Fin (k+1)) :
    (Lane.vehicle (B.panel hπ) α c (turn π)).SameCycle (Lane.initial k N M a)
      ((0,0),Lane.join b (past π (markPort (B.contacts.replace c π) (h.cut b) a))) := by
  rw [past,markPort,Weeks.cut]
  simp only [offset_layer B hπ c,Perm.mul_apply,Equiv.symm_apply_apply]
  have hv := Lane.cut_lead h (B.panel hπ) α c D ho b
  rw [← hcal] at hv
  rw [hv]
  exact Lane.first_row _ _ _ _ _ _

end Book
end Mott

