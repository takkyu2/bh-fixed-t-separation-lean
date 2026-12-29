module

public import Sweep.PrefixLoad

/-! # Exposing a specified prefix as a complete arc in an auxiliary iid probe set -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}

variable {γ E : ℝ}


def selected (f : Perm α) (P : Finset α) (x : α) (k : ℕ) :=
  x ∈ P ∧ (f^(k+1)) x ∈ P ∧ Reach f P x k

theorem reach_rare (hr : ∀ x, S.p x = r) (f : Perm α) (x : α) (k : ℕ) :
    1-(k:ℝ)*r ≤ S.law.event (fun u => Reach f (marks u) x k) := by
  let A := fun j (u : Toss α) => (f^(j+1)) x ∈ marks u
  have hb : S.law.event (fun u => ¬Reach f (marks u) x k) ≤ (k:ℝ)*r := by
    refine (S.law.event_union (range k) A ?_).trans ?_
    · intro u _ h
      unfold Reach at h
      push Not at h
      obtain ⟨j,hj,hk,h⟩ := h
      exact ⟨j-1,mem_range.mpr (by omega),by unfold A; rwa [Nat.sub_add_cancel hj]⟩
    have he (j) : S.law.event (A j) = r := (spray_mark S _).trans (hr _)
    simp only [he,sum_const,card_range,nsmul_eq_mul,le_refl]
  have ht := S.law.event_or (fun u => Reach f (marks u) x k) (fun u => ¬Reach f (marks u) x k)
  have hu : S.law.event (fun u => Reach f (marks u) x k ∨ ¬Reach f (marks u) x k) = 1 := by
    rw [Weighted.event_flag]
    exact (S.law.eval_congr (g := fun _ => 1) fun _ _ => flag_one (Classical.em _)).trans
      (Weighted.const_eval _ S.total _)
  linarith only [hb,ht,hu]

theorem unaffected_reach (h : ∀ i, 0 < i → i ≤ k → (f^i) x ≠ z) (u : Toss α) :
    Reach f (marks (setBit z true u)) x k ↔ Reach f (marks u) x k := by
  unfold Reach
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hk => ?_
  simp [setBit,h i hi hk]

omit [Fintype α] in
theorem last_distinct (h : Reach f {x} x k) (i : ℕ) (hi : 0 < i) (hk : i ≤ k) :
    (f^i) x ≠ (f^(k+1)) x := by
  intro he
  have ht : (f^(k+1-i)) x = x := by
    apply (f^i).injective
    rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le (by omega),← he]
  exact h _ (by omega : 0 < k+1-i) (by omega) (mem_singleton.mpr ht)

theorem selected_rate (hr : ∀ x, S.p x = r) (hp : 0 < r) (hu : r ≤ 1)
    (hk : (k:ℝ)*r ≤ 1/2) (h : Reach f {x} x k) :
    r^2/2 ≤ S.law.event (fun u => selected f (marks u) x k) := by
  let y := (f^(k+1)) x
  let E (u : Toss α) := Reach f (marks u) x k
  have he : 1/2 ≤ S.law.event E := (by linarith : (1:ℝ)/2 ≤ 1-k*r).trans (reach_rare S hr f x k)
  have hx (u) : E (setBit x true u) ↔ E u := unaffected_reach
    (fun i hi ht h' => h i hi ht (mem_singleton.mpr h')) u
  have hy (u) : E (setBit y true u) ↔ E u := unaffected_reach (last_distinct h) u
  by_cases hh : y = x
  · have hh' (u) : selected f (marks u) x k ↔ x ∈ marks u ∧ E u := by
      change x ∈ marks u ∧ y ∈ marks u ∧ E u ↔ _
      rw [hh,and_self_left]
    simp only [hh',spray_factor S x E hx,hr]
    nlinarith only [mul_le_mul_of_nonneg_left he hp.le,mul_le_mul_of_nonneg_left hu hp.le]
  change r^2/2 ≤ S.law.event (fun u => x ∈ marks u ∧ y ∈ marks u ∧ E u)
  rw [spray_factor S x (fun u => y ∈ marks u ∧ E u)
    (fun u => and_congr (by simp [setBit,hh]) (hx u)),spray_factor S y E hy,hr,hr]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r)]

end Mott.Wind.Resolvent
