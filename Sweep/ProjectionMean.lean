module

public import Sweep.ProjectionBlock

/-! # Small conditional averages of centered, integrable spatial gradients -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}


def cubeReady (m k q L : ℕ) (w B δ : ℝ) :=
  5 ≤ q ∧ m+1 ≤ q ∧ k ≤ q^6006 ∧ reserveCost m (((m+1:ℕ):ℝ)*w) ≤ q ∧
    q^100000 ≤ L ∧ 4*B/q ≤ δ

omit [DecidableEq τ] in
theorem projected_mean (h : Panel (P.root n) (record hd) G W)
    (hg : (P.root n).event (fun x => ¬G x) ≤ ε)
    {T : Root τ L K n m d → ℝ} (ht : (P.root n).eval T = 0)
    (htf : (P.root n).eval (fun x => |T x-F x|) ≤ δ)
    (hB : 0 ≤ B) (hb : ∀ x ∈ (P.root n).dom, |F x| ≤ B)
    (hk : k ≤ D) (hs : separation 0 u + R + 3*blockSize q ≤ D) (hd' : 0 ≤ δ)
    (hc : (P.root n).score (record hd₂) F - (P.root n).score (record hd₁) F ≤ δ^2)
    (hQ : cubeReady m k q L w B δ) (hε : 2*B*ε ≤ δ) :
    P.seen W G hd (block (blockSize q) T) u ≤ 5*δ := by
  obtain ⟨hq,hm,hj,hr,hL,hq'⟩ := hQ
  have hp : 0 < q := by omega
  let : NeZero (blockSize q) := ⟨by unfold blockSize; positivity⟩
  let J := (P.root n).forecast (record hd₁) F
  have ha : |(P.root n).eval J| ≤ δ := by
    have he := (P.root n).orthogonal (Z:=record hd₁) F
      (g:=fun _ => 1) (fun _ _ _ => rfl)
    simp only [one_mul,eval_sub,sub_eq_zero] at he
    have hh := ((P.root n).abs_eval (fun x => T x-F x)).trans htf
    rw [eval_sub,ht,zero_sub,abs_neg,he] at hh
    exact hh
  have h₁ : P.seen W G hd (block (blockSize q) J) u ≤ δ+δ :=
    (P.seen_dom h _ _).trans ((P.mix_block (n:=n) hd₁ hq hm hj hr hL hB
      (labelMean_bound (record hd₁) hB hb)).trans (add_le_add ha hq'))
  have h₂ : P.seen W G hd (block (blockSize q) (fun x => F x-J x)) u ≤ δ+δ := by
    refine P.seen_block _ _ _ fun y => ?_
    refine (P.predict_at h hg hB hb hk ?_ hd' hc).trans (add_le_add le_rfl hε)
    have hx : blockSize q ≤ L := (Nat.pow_le_pow_right hp (by decide : 60000 ≤ 100000)).trans hL
    have he := offset_length hx (0:Site L) y
    rw [zero_add] at he
    have hd₀ := extend_distance u (Spatial.offset L y)
    omega
  have h₃ := (P.seen_block_dom h (fun x => T x-F x) (blockSize q) u).trans htf
  have hh := P.seen_sub (W:=W) (G:=G) (hd:=hd) (block (blockSize q) T)
    (block (blockSize q) F) u
  have he := P.seen_sub (W:=W) (G:=G) (hd:=hd) (block (blockSize q) F)
    (block (blockSize q) J) u
  rw [show block (blockSize q) (fun x => T x - F x) =
      (fun x => block (blockSize q) T x - block (blockSize q) F x)
      from funext (block_sub _ _ _)] at h₃
  rw [show block (blockSize q) (fun x => F x - J x) =
      (fun x => block (blockSize q) F x - block (blockSize q) J x)
      from funext (block_sub _ _ _)] at h₂
  linarith only [hh,he,h₁,h₂,h₃]

end Mott.Scene.Trial
