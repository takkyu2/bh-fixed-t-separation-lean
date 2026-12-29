module

public import Sweep.SampleLimit

/-! # Reading successor events directly from the canonical return permutation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


theorem arc_pow (h : Arc f P x y) : ∃ k : ℕ, (f^k) x = y ∧ Reach f P x k := by
  induction h with
  | start => exact ⟨0,rfl,fun j hj h => by omega⟩
  | @pass y _ hn ih =>
    obtain ⟨k,rfl,hr⟩ := ih
    refine ⟨k+1,by rw [pow_succ',Perm.mul_apply],?_⟩
    intro j hj he
    rcases eq_or_lt_of_le he with h|h
    · rw [h,pow_succ',Perm.mul_apply]; exact hn
    exact hr j hj (by omega)

theorem next_pow (hx : x ∈ P) (hy : y ∈ P) :
    nextPin f P x = y ↔ ∃ k : ℕ, (f^(k+1)) x = y ∧ Reach f P x k := by
  constructor
  · intro he
    have ha := (next_arrival f hx).2
    rw [he] at ha
    obtain ⟨k,hk,hr⟩ := arc_pow ha
    exact ⟨k,by rw [pow_succ',Perm.mul_apply,hk,apply_symm_apply],hr⟩
  rintro ⟨k,hk,hr⟩
  refine (next_arrival f hx).unique ⟨hy,?_⟩
  rw [← hk,pow_succ',Perm.mul_apply,symm_apply_apply]
  exact hr.arc hx

end Mott.Marks

namespace Sweep

variable {L : ℕ}

/-- The next sample after each mark, with a complete turn allowed. -/
def follows {r : ℕ} (σ : Perm L) (X : Fin r → Label L) (τ : Equiv.Perm (Fin r)) :=
  ∀ i, ∃ k : ℕ, (σ^(k+1)) (X i) = X (τ i) ∧
    ∀ m : ℕ, 0 < m → m ≤ k → ∀ j, (σ^m) (X i) ≠ X j

/-- Independent uniform real labels, discarding collisions and short cycles. -/
def reading {r : ℕ} (τ : Equiv.Perm (Fin r)) (σ : Perm L) :=
  (∑ X : Fin r → Label L,
    if Function.Injective X ∧ (∀ i, L^2 < (orbit σ (X i)).card) ∧ follows σ X τ
      then (1:ℝ) else 0) / ((L^3:ℕ):ℝ)^r

def nextLaw (v g : ℝ) {r : ℕ} (τ : Equiv.Perm (Fin r)) (L : ℕ) :=
  ∑ σ : Perm L, law v g σ * reading τ σ

open Mott.Marks

theorem order_iff {r : ℕ} (σ : Perm L) (X : Fin r → Label L) (τ : Equiv.Perm (Fin r)) :
    Order X τ σ ↔ follows σ X τ := by
  unfold Order follows
  apply forall_congr'
  intro i
  rw [next_pow (root_mem X i) (root_mem X (τ i))]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  unfold Reach
  refine forall_congr' fun m => forall_congr' fun _ => forall_congr' fun _ => ?_
  simp [roots,eq_comm]

theorem reading_eq {r : ℕ} (τ : Equiv.Perm (Fin r)) (σ : Perm L) :
    reading τ σ = score (L^2) τ σ := by
  rw [reading,score,Mott.unif_eval,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow (L^3) r]
  congr 1
  refine sum_congr rfl fun X _ => ?_
  rw [outcome,order_iff]
  unfold Mott.flag Mott.Long
  simp only [show Mott.orbit σ = orbit σ from rfl]

theorem nextLaw_eq {v g : ℝ} {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    nextLaw v g τ = succession v g τ := by
  funext L
  simp only [nextLaw,reading_eq,succession,avg]

end Sweep
