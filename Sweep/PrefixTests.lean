module

public import Sweep.LongCalendar

/-! # Uniform trial tests independent of the duration outside the strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}

variable {ι : Type} {I : Finset ι} {X Y : Finset (Site L)} {W : ι → Finset (Site L)}
  {R : ℕ} {s : ℝ}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
open Thin Filter
open scoped Topology

variable {b Q V : ℕ} {q : ℝ}

open Calendar Catalogue

variable {l₀ : ℕ}


namespace MeshSize
variable (H : MeshSize s r w l₀)
include H

omit [DecidableEq τ] in
theorem prefix_ban (hm : l₀ ≤ m) (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hx : X.card ≤ V)
    (B : Calendar τ l₀ d) (hacc : Accuracy s r q V d b) :
    lossFactor m d r * ((B.extend hm).layers.card * ((touches X).card * bellRate n d r w)) ≤ 1 := by
  refine le_trans ?_ (H.ban hn hd hx B hacc)
  rw [(B.extend hm).layers_card,B.layers_card]
  have hn' := (H.bell_estimate hn hd).1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (intensity_le hm) (Nat.cast_nonneg _)) (by positivity)

omit [DecidableEq τ] in
theorem debris_small (hm : l₀ ≤ m) (hn : m ≤ n) (hx : X.card ≤ V) (B : Calendar τ l₀ d)
    (hacc : Accuracy s r q V d (B.layersᶜ).card) :
    Real.exp (2*q) * (X.card * missed (B.extend hm).initialLayers.card m n d
      ((B.extend hm).initialLayers \ (B.extend hm).layers).card r w) ≤ 1 := by
  have ht := H.pos
  have hh := strength_pos
  refine le_trans ?_ hacc.stray
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr hx) (H.before hn B hm)
      (by unfold missed Thin.residual intensity; positivity) (Nat.cast_nonneg _))
    (Real.exp_pos _).le

omit [NeZero K] in
theorem prefix_free (hm : l₀ ≤ m) (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8) (hn : 2048 ≤ n+1)
    (hd : 1 ≤ d) (hx : X.card ≤ V) (B : Calendar τ l₀ d)
    (hacc : Accuracy s r q V d b) (test : Clock τ X → Prop)
    (ht : TrialBound (H.bell_estimate hn hd).1 q test) :
    Real.exp (2*q) * proposal (localRate r w h) (launches hk n d (B.extend hm).layers (touches X))
        (fun A => flag (¬ ((B.extend hm).grid hk hL n X).accepts test A)) ≤
      freeZ (localRate r w h) (launches hk n d (B.extend hm).layers (touches X)) := by
  have ha := (H.bell_estimate hn hd).1
  have hthin := H.thin hL hh
  have he := (B.extend hm).proposal_bound hk hthin ha test
  have hsq := (mul_le_mul_of_nonneg_left (H.squares_bound hn hd hx B)
    (Real.exp_pos (2*q)).le).trans hacc.collide
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_add]
  refine mul_le_of_le_one_left (freeZ_pos hthin.nonneg _).le ?_
  exact (add_le_add hsq ht).trans (by norm_num)

theorem prefix_trials (hm : l₀ ≤ m) (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n) (hd : 1 ≤ d) (hd' : d ≤ m+1)
    (B : Calendar τ l₀ d) (hacc : Accuracy s r q V d (B.layersᶜ).card)
    (hsep : spaced R I W) (hr : 1 ≤ R) (hs : 0 ≤ q) (hs' : 2*q ≤ R)
    (hc : ∀ i ∈ I, (W i).card ≤ V) (test : ∀ i, Clock τ (W i) → Prop)
    (ht : ∀ i ∈ I, TrialBound (H.bell_estimate hn hd).1 q (test i)) :
    (particles L K n m).massOn (localRate r w h) univ
      (fun A => flag (∀ i ∈ I, ¬ (B.extend hm).prefixPass hk hL (W i) (test i) A)) ≤
      2 * Real.exp (I.card * (2-q)) * (particles L K n m).partition (localRate r w h) univ :=
  ((H.thin hL hh).prefix_windows (B.extend hm) hk hd' hsep hr hs hs'
    (fun i A => ¬((B.extend hm).grid hk hL n (W i)).accepts (test i) A)
    (fun i hi => H.prefix_free hm hk hL hh hn hd (hc i hi) B hacc (test i) (ht i hi))
    (fun i hi => H.prefix_ban hm hn hd (hc i hi) B hacc)
    (fun i hi => H.debris_small hm hn' (hc i hi) B hacc)).simultaneous
    (fun _ hA hf i hi => (B.extend hm).prefix_fail hk hL hA (hf i hi))

end MeshSize
namespace Timing
variable (H : Timing s r q V Q b d l₀ w)
include H

theorem prefix_simultaneous (hm : l₀ ≤ m) (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n)
    (hsep : spaced R I W) (hr : 1 ≤ R) (hs : 0 ≤ q) (hs' : 2*q ≤ R)
    (hc : ∀ i ∈ I, (W i).card ≤ V) (test : ∀ i, Clock (Fin Q × Fin b) (W i) → Prop)
    (ht : ∀ i ∈ I, TrialBound (H.rate hn) q (test i)) :
    (particles L K n m).massOn (localRate r w h) univ
      (fun A => flag (∀ i ∈ I, ¬ (H.blocks.calendar.extend hm).prefixPass hk hL (W i) (test i) A)) ≤
      2 * Real.exp (I.card * (2-q)) * (particles L K n m).partition (localRate r w h) univ :=
  H.mesh.prefix_trials hm hk hL hh hn hn' H.blocks.margin (by have := H.blocks.width; omega)
    H.blocks.calendar (by rw [H.blocks.off]; exact H.accuracy) hsep hr hs hs' hc test ht

end Timing
end Mott

