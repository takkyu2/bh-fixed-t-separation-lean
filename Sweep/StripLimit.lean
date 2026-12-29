module

public import Sweep.StripForce

/-! # Passing the sum over strips to continuous imaginary time -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

open Signal
variable [NeZero (3*H)] {garden : Garden H L}
  {g₀ u₀ z₀ : ℕ} {π : Reel p n m} {coin : Toss B.Mark}


variable {r₀ h₀ w₀ : ℝ}

theorem all_layers (hc : Climb ℓ g₀ u₀ z₀ L) (hx : ℓ.o = fun _ => 2) (hz : ℓ.zoned L)
    (E : Weeks κ l₀ m) (cal : Calendar τ l₀ d) (hM : 0 < M)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : L^3 ≤ K)
    (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (hr : 0 ≤ r₀) (hw : 0 ≤ w₀)
    (garden : Garden H L) (i : Axis) :
    (L:ℝ) * (∑ b, Book.meshStrip E b α garden cal hk hL hp P ℓ i) ≤
      resistance ℓ * (2 * meshI L K hp n m 0 hr hw i) := by
  rw [meshI_shift hp n m 0 h₀,meshI,actual,Weighted.joint_eval]
  simp only [Book.meshStrip,← Weighted.eval_sum]
  rw [← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_mul]
  refine (P.histories K).eval_mono fun z hz' => ?_
  have ht : canonW (L^3) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  simp only [dite_eq_left ht,Weighted.positive_eval]
  exact strip_mean (B := registerFilm (E.book cal) hk hL hp ht) (α := α) hc hx hz
    (order_of_book (E := E) rfl ho) hM garden i

variable {γ s₀ : ℝ}

omit [NeZero K] [NeZero p] in
theorem strip_limit (T : MeshSize s₀ r₀ w₀ m) (hL : 3 ≤ L) (i : Axis)
    (garden : Garden H L) (hz : ℓ.zoned L) (ho : ℓ.o = fun _ => 2)
    (hc : Climb ℓ g₀ u₀ z₀ L) (hM : 0 < M)
    (E : Weeks κ l₀ m) (cal : Calendar τ l₀ d) (α : Stamp N M ≃ τ)
    (ht : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hb : ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r₀) h (w₀/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) →
      ∃ hk : 2 ≤ L^3, ∀ b' j,
        γ/2 ≤ Book.meshStrip E b' α garden cal hk hL le_rfl P ℓ j) :
    ↑(κ+1:ℕ) * gain ℓ γ ≤ I L r₀ (beta s₀ r₀) i / L := by
  have hw : 0 ≤ w₀ := by linarith only [T.lower]
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hl,T.length]
  refine ge_of_tendsto (meshI_limit hL le_rfl m 0 T.pos.le hw i) ?_
  filter_upwards [hb] with n hn
  obtain ⟨h,P,hp⟩ := project_uniform T hL n
  obtain ⟨hk,ha⟩ := hn h P hp
  have hd := resistance_pos ℓ
  have hm := sum_le_sum (s := univ) (fun b _ => ha b i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hm
  have he := (mul_le_mul_of_nonneg_left hm hl.le).trans
    (all_layers hc ho hz E cal hM ht hk hL le_rfl P T.pos.le hw garden i)
  rw [gain,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [he]

end Mott.Wind

