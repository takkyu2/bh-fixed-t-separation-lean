module

public import Mott.RowCount
public import Mott.TimeChoice

/-! # Common constants on each dyadic interval of exchange times

Keep the row count fixed and vary only the width and number of fine layers.
All auxiliary choices are made before choosing the physical torus.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology

namespace Mott
open MeshSize Schedule

variable {s t r q : ℝ} {d b V Q : ℕ}

theorem Accuracy.reduce_time (h : Accuracy t r q V d b) (hr : 0 < r) (hs : s ≤ t) :
    Accuracy s r q V d b := by
  have hp := strength_pos
  refine ⟨h.dilute, h.small, le_trans ?_ h.ban, le_trans ?_ h.collide, le_trans ?_ h.stray⟩
  · unfold banCost densityCap loadCap
    gcongr
  · unfold collisionCost
    gcongr
  · unfold strayCost strayCap tailCap
    gcongr

theorem layers_across (hs : 0 < s) (Q P : ℕ) (hQ : 1 ≤ Q) (hP : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, s ≤ t → ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ c : ℕ, P ≤ c ∧ ∃ w : ℝ, 512 ≤ w ∧ w ≤ 1024 ∧ beta t r = ((Q*c:ℕ):ℝ)*w := by
  obtain ⟨δ,hδ,h⟩ := many_layers hs Q (2*P) hQ (by omega)
  refine ⟨δ,hδ,fun t ht r hr he => ?_⟩
  obtain ⟨a,ha,y,hy,_,heq⟩ := h r hr he
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hl : (P:ℝ)*1024 ≤ beta t r / Q := by
    rw [le_div_iff₀ hq]
    refine le_trans ?_ (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 2*r^2) : beta s r ≤ beta t r)
    change _ ≤ beta s r
    rw [heq, Nat.cast_mul]
    have hu : 2*(P:ℝ) ≤ a := by exact_mod_cast ha
    calc
      _ = (Q:ℝ) * (2*P) * 512 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨c,w,hw,hw',hw''⟩ := choose_layers (by norm_num : (0:ℝ) < 512)
    (show 512 ≤ beta t r / Q by linarith)
  have h1 : (P:ℝ) ≤ ((c+1:ℕ):ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) (c+1))]
  refine ⟨c+1,by exact_mod_cast h1,w,hw,by linarith,?_⟩
  rw [Nat.cast_mul,(div_eq_iff hq.ne').mp hw'']; ring

theorem timing_dyadic (hs : 2048 ≤ s) (q : ℝ) (V b₀ Q : ℕ)
    (hl : s ≤ (Q:ℝ)) (hu : (Q:ℝ) ≤ 2*s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc s (2*s), ∀ r, 0 < r → r ≤ δ →
      ∃ b d m w, b₀ ≤ b ∧ Timing t r q V Q b d m w := by
  obtain ⟨d,hd,ha⟩ := accuracy_interval (2*s) q V
  obtain ⟨ε,hε,he⟩ := ha (Q*(2*d))
  have hq : 1 ≤ Q := by exact_mod_cast (show (1:ℝ) ≤ Q by linarith)
  obtain ⟨δ,hδ,hg⟩ := layers_across (by linarith : 0 < s) Q (4*d+b₀) hq (by omega)
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  rintro t ⟨ht,ht'⟩ r hr h'
  have hacc := (he _ hr (le_min_iff.mp h').1).reduce_time hr ht'
  obtain ⟨c,hc,w,hw,hw',hclock⟩ := hg t ht r hr (le_min_iff.mp h').2
  let b := c - 2*d
  have hb : c = b+2*d := by unfold b; omega
  have hp : 0 < Q*c := Nat.mul_pos hq (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hm] at hclock
  have H : MeshSize t r w m := ⟨hs.trans ht,hr,hacc.small,hw,hw',hclock⟩
  have B : Blocks Q b d m := ⟨hd,by omega,hq,hm.symm.trans (congrArg (Q * ·) hb)⟩
  exact ⟨b,d,m,w,by omega,⟨H,B,hacc,by linarith,by linarith⟩⟩

namespace Schedule.Sizing

variable {a g K k v z H R B : ℕ} {σ : ℝ}
set_option exponentiation.threshold 200000 in
theorem dyadic_rows (h : Sizing a g K k v z H R B σ)
    (hl : (z:ℝ)^100000 ≤ s) (hu : s ≤ (z:ℝ)^100001) :
    ∃ M : ℕ, Rows z M ∧ s ≤ (↑((M+1)*R:ℕ):ℝ) ∧ (↑((M+1)*R:ℕ):ℝ) ≤ 2*s := by
  have hs : (R:ℝ) ≤ s := (Nat.cast_le.mpr h.small_span).trans
    ((le_self_pow₀ h.one (by decide : 100000 ≠ 0)).trans hl)
  obtain ⟨M,h₁,h₂⟩ := round_rows h.rate hs
  refine ⟨M,⟨?_,?_⟩,h₁,h₂⟩
  · have he : z^100000 ≤ (M+1)*R := by exact_mod_cast hl.trans h₁
    rw [show z^100000 = z^99999*z from pow_succ _ 99999] at he
    exact Nat.le_of_mul_le_mul_right
      (he.trans (Nat.mul_le_mul_left _ h.small_span)) h.pos
  have he : (M+1)*R ≤ z*z^100001 := by
    have hh := h₂.trans (mul_le_mul (by linarith only [h.large] : (2:ℝ) ≤ z)
      hu ((Nat.cast_nonneg _).trans hs) h.realpos.le)
    exact_mod_cast hh
  rw [show z^100002 = z*z^100001 from pow_succ' _ 100001]
  exact (Nat.le_mul_of_pos_right _ h.rate).trans he

end Schedule.Sizing
end Mott
