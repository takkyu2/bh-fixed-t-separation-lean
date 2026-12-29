module

public import Sweep.BraidShare

/-! # Uniform approximation of the reversible intensity even for stopped windows -/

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


omit [NeZero L] in
theorem safe_mass (hQ : 1 ≤ Q) (hs : roundSafe D s Q m k R δ c U)
    (hd : 2*δ*Q ≤ (L:ℝ)^3) (hΛ : 2*Q*Λ ≤ (L:ℝ)^3) :
    Λ ≤ touchMass D U c := by
  have hp : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have ht := hs.1.lower ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs.2.2.1 zero_le_two) (Nat.cast_nonneg Q)).trans hd)
  exact le_of_mul_le_mul_left (hΛ.trans ht) (by positivity : (0:ℝ) < 2*Q)

omit [NeZero L] in
theorem intensity_safe (hb : D.Built) (hQ : 1 ≤ Q) (hΛ : 0 < Λ) (hn : 0 < n)
    (hs : roundSafe D s Q m k R δ c U) (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hd : 2*δ*Q ≤ (L:ℝ)^3) (hl : 2*Q*Λ ≤ (L:ℝ)^3) (hk : (k:ℝ)*Q ≤ ρ*(L:ℝ)^3)
    (h : P ⊆ U) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    |intensity D P U n Λ x y c - reachShare (D.run c) P n x * reachShare (D.run c) P n y| ≤
      intensityError α n k m Λ R ρ δ := by
  have ht := safe_mass D hQ hs hd hl
  have hu := intensity_delta D hb hΛ hn ht h hx hy hne hs.2.1.1
  have hm := pair_contact D hb hQ hs.2.1 hk hρ hR hs.2.2.2 h hx hy hne n
  have he : touchLoss U m R ρ ≤ δ^2 * (R+m) + ρ*Fintype.card α :=
    add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      hs.2.2.1 2) (by positivity)) le_rfl
  obtain ⟨hp,hh⟩ := strength_bound D hΛ ht U n c
  rw [← ideal_intensity D hb (hΛ.trans_le ht) P hn]
  refine (abs_sub_le _ _ _).trans (add_le_add hu ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul (hm.trans (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl))
    hh hp (by positivity)

end Mott.Wind.Resolvent
