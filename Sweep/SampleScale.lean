module

public import Sweep.SampleSwap

/-! # A macroscopic observation length chosen independently of the temperature -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


variable {Ω : Type} {u : Ω → Wiring p} {Y : Weighted Ω} {B : ℝ}
open Profile Tip


variable {L d : ℕ}

def duration (L d : ℕ) := L^3 / d + 1

def exchangeCost (L r d : ℕ) (B : ℝ) :=
  2*((d:ℝ)^2 * |B|) + 2*((d:ℝ)/L) + 5*((r:ℝ)^2 * (1/d + 2/((L^3:ℕ):ℝ)))

theorem duration_room (hd : 0 < d) (hl : d ≤ L) : L^2 ≤ duration L d := by
  refine le_trans ?_ (Nat.le_succ _)
  apply (Nat.le_div_iff_mul_le hd).mpr
  exact (Nat.mul_le_mul_left (L^2) hl).trans_eq (pow_succ L 2).symm

theorem move_bound (hd : 0 < d) (hl : d ≤ L) (r : ℕ) (B : ℝ) :
    moveError r (L^2) (duration L d) (L^3) |B| ≤ exchangeCost L r d B := by
  have hL : 0 < L := hd.trans_le hl
  have hn : 0 < (duration L d:ℝ) := by unfold duration; positivity
  have hv : ((L^3:ℕ):ℝ) ≤ d * (duration L d:ℝ) := by
    exact_mod_cast (show L^3 ≤ d * (L^3/d + 1) by
      rw [Nat.mul_add,Nat.mul_one]; have := Nat.div_add_mod (L^3) d
      have := Nat.mod_lt (L^3) hd; omega)
  have h₁ : ((L^3:ℕ):ℝ)/duration L d ≤ (d:ℝ) := (div_le_iff₀ hn).mpr hv
  have h₂ : ((L^2:ℕ):ℝ)/duration L d ≤ (d:ℝ)/L := by
    apply (div_le_div_iff₀ hn (by positivity : 0 < (L:ℝ))).mpr
    rwa [← Nat.cast_mul,← pow_succ]
  have h₃ : ((duration L d:ℝ)+1)/((L^3:ℕ):ℝ) ≤ (1/(d:ℝ) + 2/((L^3:ℕ):ℝ)) := by
    have he : (((L^3/d : ℕ):ℝ)*d) ≤ ((L^3:ℕ):ℝ) := by exact_mod_cast Nat.div_mul_le_self (L^3) d
    rw [duration,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith only [he]
  unfold moveError exchangeCost
  gcongr

theorem mesh_swap [NeZero L] {u : Ω → Wiring (L^3)} (hy : Y.total = 1)
    (hd : 0 < d) (hl : d ≤ L) (hc : Controlled Y u (duration L d) B)
    (hij : i ≠ j) (τ : Wiring r) :
    |Y.eval (fun z => score (L^2) (τ * swap i j) (u z)) -
      Y.eval (fun z => score (L^2) τ (u z))| ≤
    Y.eval (fun z => second (L^2) (u z)) - 2*Y.eval (fun z => gramMass (u z)) +
      exchangeCost L r d B := by
  have hh : Controlled Y u (duration L d) |B| := fun h => (hc h).trans (le_abs_self _)
  exact (hh.interchange (abs_nonneg _) hy (Nat.succ_pos _) (duration_room hd hl) hij τ).trans
    (add_le_add le_rfl (move_bound hd hl r B))

end Mott.Marks
