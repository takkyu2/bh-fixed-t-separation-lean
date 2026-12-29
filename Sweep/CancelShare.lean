module

public import Sweep.CancelYoung

/-! # Separating loss of prefix length from contact approximation error -/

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


def earlyPower (f : Perm α) (P : Finset α) (n : ℕ) (q : α → ℝ) (x : α) :=
  flag (¬Reach f P x n) * arc f P q x ^ 2

def arcSign (f : Perm α) (x y : α) := 2 * flag (y ∈ loop f x) - 1

def signedPair (f : Perm α) (P : Finset α) (q : α → ℝ) (x y : α) :=
  arcSign f x y * arc f P q x * arc f P q y

theorem sign_abs (f : Perm α) (x y : α) : |arcSign f x y| = 1 := by
  by_cases h : y ∈ loop f x <;> norm_num [arcSign,flag,h]

theorem sign_flip (he : FlipAt f g a b) (ha : Arc f P x a) (hb : Arc f P y b)
    (hn : x ≠ y) : arcSign g x y = -arcSign f x y := by
  unfold arcSign
  rw [propext (crossed_loop he ha hb hn)]
  by_cases h : y ∈ loop f x <;> norm_num [flag,h]

omit [Fintype α] in
theorem share_error_le (hx : x ∈ P) (hy : y ∈ P) (hn : 0 < n)
    {w u : ℝ} (hw : |w - reachShare f P n x * reachShare f P n y| ≤ u) :
    w ≤ 1+u ∧ |1-w| ≤ u + flag (¬Reach f P x n) + flag (¬Reach f P y n) := by
  have hh := mul_le_mul (share_unit f P n x).2 (share_unit f P n y).2
    (share_unit f P n y).1 zero_le_one
  have hp := mul_nonneg (share_unit f P n x).1 (share_unit f P n y).1
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  refine ⟨by linarith only [h₂,hh],abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [h₂,hh,flag_nonneg (¬Reach f P x n),flag_nonneg (¬Reach f P y n)]
  by_cases ha : Reach f P x n
  swap
  · rw [flag_one ha]
    linarith only [h₁,hp,flag_nonneg (¬Reach f P y n)]
  by_cases hb : Reach f P y n
  swap
  · rw [flag_one hb]
    linarith only [h₁,hp,flag_nonneg (¬Reach f P x n)]
  rw [share_full hx ha hn,share_full hy hb hn] at h₁
  linarith only [h₁,flag_nonneg (¬Reach f P x n),flag_nonneg (¬Reach f P y n)]

theorem unweighted_error (hx : x ∈ P) (hy : y ∈ P) (hn : 0 < n)
    {w u : ℝ} (hw : |w - reachShare f P n x * reachShare f P n y| ≤ u)
    (he : 0 < e) (q : α → ℝ) :
    |(1-w)*signedPair f P q x y| ≤
      (u+e)*(arc f P q x^2 + arc f P q y^2) +
      e⁻¹*(earlyPower f P n q x + earlyPower f P n q y) := by
  let a := arc f P q x
  let b := arc f P q y
  have ht : 0 ≤ u := (abs_nonneg _).trans hw
  have hd : |a*b| ≤ a^2+b^2 := by simpa [abs_mul] using young_pair zero_lt_one a b
  rw [signedPair,mul_assoc (arcSign _ _ _),abs_mul,abs_mul (arcSign _ _ _),sign_abs,one_mul]
  refine (mul_le_mul_of_nonneg_right (share_error_le hx hy hn hw).2 (abs_nonneg _)).trans ?_
  have ha := stop_one he a b (¬Reach f P x n)
  have hb := stop_one he b a (¬Reach f P y n)
  rw [mul_comm b a] at hb
  unfold earlyPower
  unfold a b at ha hb hd
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hd ht]

end Mott.Wind.Resolvent
