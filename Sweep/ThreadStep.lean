module

public import Sweep.OrbitCut

/-! # Eliminating one label of a cycle with a larger hopping coefficient -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

def changed (v c : ℝ) (A : Finset (Label L)) (j : Label L) :=
  if j ∈ A then c else v

theorem changed_pos (hv : 0 ≤ v) (hc : 0 ≤ c) (A : Finset (Label L)) (j) :
    0 ≤ changed v c A j := by unfold changed; split <;> assumption

theorem thread_pos (b : ℝ) (hw : ∀ j, 0 ≤ w j) (σ : Perm L) (i : Label L) (h : Small K C) :
    0 ≤ thread b w σ i K :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
    (heat_pos (cloud_off b hw) _ _) (h.positive _ _)

def term (n : ℕ) (b v c : ℝ) (i : Label L) (K : Matrix (Site L) (Site L) ℝ) (σ : Perm L) :=
  if (orbit σ i).card = n then thread b (changed v c (orbit σ i)) σ i K else 0

theorem term_pos (n : ℕ) (b : ℝ) (hv : 0 ≤ v) (hc : 0 ≤ c) (i : Label L)
    (h : Small K C) (σ : Perm L) : 0 ≤ term n b v c i K σ := by
  unfold term
  split
  · exact thread_pos _ (changed_pos hv hc _) _ _ h
  exact le_rfl

theorem singleton_term (i : Label L) (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hK : Small K C) (hC : 0 ≤ C) (σ : Perm L) :
    term 1 b v c i K σ ≤
      Real.exp (2*b + 6*c) * C * sewn b (fun _ => v) σ := by
  unfold term
  split
  next he =>
    have hi : σ i = i := by
      obtain ⟨j,hj⟩ := card_eq_one.mp he
      have h₁ : i ∈ orbit σ i := Mott.orbit_self _ _
      have h₂ : σ i ∈ orbit σ i := mem_filter.mpr ⟨mem_univ _,
        Equiv.Perm.sameCycle_apply_right.mpr .rfl⟩
      rw [hj,mem_singleton] at h₁ h₂
      exact h₂.trans h₁.symm
    have h := close_thread hi hb (changed_pos hv hc (orbit σ i)) (fun _ => hv)
      (fun j hj => by simp [changed,fixed_orbit hi,hj]) hK hC
    simpa only [changed,show i ∈ orbit σ i from Mott.orbit_self _ _,↓reduceIte,
      Real.exp_add,mul_assoc] using h
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hC)
    (sum_nonneg fun _ _ => heat_pos (cloud_off b (fun _ => hv)) _ _)

theorem shorten (n : ℕ) (i k : Label L) (ht : τ i = i)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : 0 ≤ c) (hK : Small K C) (hC : 0 ≤ C) :
    ((L^3:ℕ):ℝ) * term (n+2) b v c i K (τ * Equiv.swap i k) ≤
      Real.exp (2*b) * term (n+1) b v c k (singleHeat L c * K) τ := by
  have hp := term_pos (n+1) b hv hc k ((Small.single hc).mul hK hC) τ
  by_cases hk : k = i
  · subst k
    have h : (τ * Equiv.swap i i) i = i := by simp [ht]
    have he : (orbit (τ * Equiv.swap i i) i).card ≠ n+2 := by rw [fixed_orbit h,card_singleton]; omega
    rw [term,ite_eq_right he,mul_zero]
    exact mul_nonneg (Real.exp_pos _).le hp
  have he : ∀ j, j ≠ i → changed v c (orbit (τ * Equiv.swap i k) i) j =
      changed v c (orbit τ k) j := by
    intro j hj; simp [orbit_insert ht hk,changed,hj]
  simp only [term,orbit_length ht hk,Nat.succ.injEq]
  split
  · have h := cut ht hk hb (changed_pos hv hc _) (changed_pos hv hc _) he hK.positive
    rw [show changed v c (orbit (τ * Equiv.swap i k) i) i = c by
      exact ite_eq_left (Mott.orbit_self _ _)] at h
    exact h
  simp

end Kernel
end Sweep
