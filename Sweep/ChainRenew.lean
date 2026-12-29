module

public import Sweep.ChainRoute

/-! # Uniformly attenuated resolvent of a directed chain -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

theorem Gap.flip (hg : Gap K a) : Gap Kᵀ a := by
  intro u hu
  rw [energy_flip]
  exact hg u hu

variable [DecidableEq X]

def Renew (d : ℝ) (K R : Matrix X X ℝ) := (1 - d • K)*R = 1

theorem Renew.reverse (h : Renew d K R) : R*(1 - d • K) = 1 :=
  mul_eq_one_comm.mp h

theorem Renew.flip (h : Renew d K R) : Renew d Kᵀ Rᵀ := by
  have hh := congrArg Matrix.transpose h.reverse
  rwa [transpose_mul,transpose_sub,transpose_smul,transpose_one] at hh

theorem Renew.eq (h : Renew d K R) : R = 1 + d • (K*R) := by
  rw [Renew,sub_mul,one_mul,smul_mul_assoc,sub_eq_iff_eq_add] at h
  exact h

theorem Renew.comm (h : Renew d K R) (hd : d ≠ 0) : Commute R K := by
  have hh := h.reverse
  rw [mul_sub,mul_one,mul_smul_comm,sub_eq_iff_eq_add] at hh
  exact smul_right_injective _ hd (add_left_cancel (hh.symm.trans h.eq))

theorem Renew.slow_comm (h : Renew d K R) (hd : d ≠ 0) : Commute R (slow K) := by
  change R * slow K = slow K * R
  rw [slow,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,one_mul,mul_one,(h.comm hd).eq]

theorem Renew.action (h : Renew d K R) (A : Matrix X X ℝ) :
    R*A = A + d • (K*(R*A)) := by
  calc
    _ = (1 + d • (K*R))*A := congrArg (· * A) h.eq
    _ = _ := by rw [add_mul,one_mul,smul_mul_assoc,mul_assoc]

end Sweep.Chain
