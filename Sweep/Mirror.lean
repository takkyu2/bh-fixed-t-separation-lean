module

public import Sweep.PriorGates

/-! # Physical time reversal at a single unconstrained seam -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {ι τ : Type} {p N M : ℕ}

def reflectTime (N M : ℕ) : Perm (Stamp N M) where
  toFun z := (z.1.rev,z.2.rev)
  invFun z := (z.1.rev,z.2.rev)
  left_inv := by intro t; simp
  right_inv := by intro t; simp

def mirrorWire (N M : ℕ) (ξ : Wiring p) : Perm (Port p N M) :=
  dial (seamOnly N M ξ⁻¹) * Equiv.prodCongr (reflectTime N M) (Equiv.refl _)

theorem mirror_apply (ξ : Wiring p) (t : Stamp N M) (a : Fin p) :
    mirrorWire N M ξ (t,a) = dial (seamOnly N M ξ⁻¹) (reflectTime N M t,a) := rfl

theorem mirror_shift (ξ : Wiring p) (z : Port p N M) :
    mirrorWire N M ξ (dial (seamOnly N M ξ) z) = (reflectTime N M z.1,z.2) := by
  obtain ⟨⟨i,j⟩,a⟩ := z
  rw [dial_apply,mirror_apply]
  cases j using Fin.lastCases with
  | cast j => simp [reflectTime,seamOnly,terminal,Fin.rev_succ,Fin.rev_castSucc]
  | last =>
    cases i using Fin.lastCases with
    | cast i => simp [reflectTime,seamOnly,terminal,Fin.rev_succ,Fin.rev_castSucc]
    | last => simp [reflectTime,seamOnly,terminal]

theorem mirror_cuts (ξ : Wiring p) (z : Port p N M) :
    (mirrorWire N M ξ z).1.2 = 0 ↔ z.1.2 = 0 := by
  obtain ⟨⟨i,j⟩,a⟩ := z
  rw [mirror_apply]
  cases j using Fin.cases with
  | zero => simp [reflectTime]
  | succ j => simp [reflectTime,Fin.rev_succ]

theorem mirror_inner (ξ : Wiring p) (i : Fin (M+1)) (hi : i ≠ 0) (a : Fin p) :
    mirrorWire N M ξ (cut N i,a) = (cut N (-i),a) := by
  rw [mirror_apply]
  cases i using Fin.cases with
  | zero => contradiction
  | succ i =>
    simp only [cut,reflectTime,Equiv.coe_fn_mk,Fin.rev_zero,Fin.rev_succ,dial_apply,tick_edge,
      rotate_mid,seamOnly,terminal,Prod.mk.injEq,Fin.castSucc_ne_last,ite_false,
      Perm.one_apply,Prod.mk.injEq,and_true]
    apply Fin.ext
    rw [Fin.val_neg',Nat.mod_eq_of_lt (by simp)]
    simp; omega

namespace Stage
variable (D : Stage ι τ p) (α : Stamp N M ≃ τ) (c : Toss ι) (ξ : Wiring p)

theorem index_step (t : Stamp N M) :
    (D.reindex α.symm.toEmbedding).stepAt c t = D.stepAt c (α t) := by
  simpa using D.reindex_apply c α.symm.toEmbedding (α t)

theorem reverse_machine [DecidableEq ι] :
    ((D.reindex ((reflectTime N M).trans α).symm.toEmbedding).machine ξ⁻¹).run c =
      mirrorWire N M ξ * (((D.reindex α.symm.toEmbedding).machine ξ).run c)⁻¹ *
        (mirrorWire N M ξ)⁻¹ := by
  let R := reflectTime N M
  let E := mirrorWire N M ξ
  let A := D.reindex α.symm.toEmbedding
  let B := D.reindex (R.trans α).symm.toEmbedding
  let f := (A.machine ξ).run c
  let g := (B.machine ξ⁻¹).run c
  change g = E * f⁻¹ * E⁻¹
  suffices g * E * f = E by
    apply mul_right_cancel (b := E)
    apply mul_right_cancel (b := f)
    rw [this]; group
  ext ⟨t,a⟩ : 1
  change dial (seamOnly N M ξ⁻¹)
    (B.flip c (mirrorWire N M ξ (dial (seamOnly N M ξ) (A.flip c (t,a))))) = _
  rw [mirror_shift,← A.step_apply]
  change dial (seamOnly N M ξ⁻¹) (B.flip c (R t,A.stepAt c t a)) = _
  rw [← B.step_apply]
  have he : B.stepAt c (R t) = A.stepAt c t := by
    unfold B A
    rw [index_step,index_step,Equiv.trans_apply]
    exact congrArg (fun u => D.stepAt c (α u)) (R.symm_apply_apply t)
  rw [he,A.twice]
  rfl

end Stage
end Mott

