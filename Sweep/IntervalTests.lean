module

public import Sweep.IntervalWindows

/-! # A simultaneous dual test with the one-strip accuracy constants -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


variable {X Y : Finset (Site L)} {l u : Fin (m+1)} {x y : Site L}
  {b f : Fin (k+1)} {z : Film (Site L) K n m}
  {r w h s : ℝ} {R : ℕ} {ι : Type} {I : Finset ι}
  {W : ι → Finset (Site L)} {J : ι → Fin (k+1)}


variable [NeZero K] [Fintype τ] [DecidableEq τ]
  {V Q b : ℕ} {q : ℝ}
open Weeks Calendar Thin Catalogue

namespace MeshSize
variable (H : MeshSize s r w l₀)
include H

omit [DecidableEq τ] in
theorem interval_ban (E : Weeks k l₀ m) (v : Fin (k+1)) (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hx : X.card ≤ V)
    (B : Calendar τ l₀ d) (hacc : Accuracy s r q V d b) :
    lossFactor m d r * ((portion (E.book B) v).layers.card * ((touches X).card * bellRate n d r w)) ≤ 1 := by
  refine le_trans ?_ (H.ban hn hd hx B hacc)
  rw [(portion (E.book B) v).layers_card,B.layers_card]
  have hn' := (H.bell_estimate hn hd).1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (intensity_le E.lower) (Nat.cast_nonneg _)) (by positivity)

omit [DecidableEq τ] in
theorem interval_small (E : Weeks k l₀ m) (v : Fin (k+1)) (hn : m ≤ n) (hx : X.card ≤ V) (B : Calendar τ l₀ d)
    (hacc : Accuracy s r q V d (B.layersᶜ).card) :
    Real.exp (2*q) * (X.card * missed (E.sectionLayers v).card m n d
      ((E.sectionLayers v) \ (portion (E.book B) v).layers).card r w) ≤ 1 := by
  have ht := H.pos
  have hh := strength_pos
  refine le_trans ?_ hacc.stray
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr hx) (H.inside E B v hn)
      (by unfold missed Thin.residual intensity; positivity) (Nat.cast_nonneg _))
    (Real.exp_pos _).le

omit [NeZero K] in
theorem interval_free (E : Weeks k l₀ m) (v : Fin (k+1)) (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8) (hn : 2048 ≤ n+1)
    (hd : 1 ≤ d) (hx : X.card ≤ V) (B : Calendar τ l₀ d)
    (hacc : Accuracy s r q V d b) (test : Clock τ X → Prop)
    (ht : TrialBound (H.bell_estimate hn hd).1 q test) :
    Real.exp (2*q) * proposal (localRate r w h) (launches hk n d (portion (E.book B) v).layers (touches X))
        (fun A => flag (¬ ((portion (E.book B) v).grid hk hL n X).accepts test A)) ≤
      freeZ (localRate r w h) (launches hk n d (portion (E.book B) v).layers (touches X)) := by
  have ha := (H.bell_estimate hn hd).1
  have hthin := H.thin hL hh
  have he := (portion (E.book B) v).proposal_bound hk hthin ha test
  have hsq := (mul_le_mul_of_nonneg_left (H.squares_bound hn hd hx B)
    (Real.exp_pos (2*q)).le).trans hacc.collide
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_add]
  refine mul_le_of_le_one_left (freeZ_pos hthin.nonneg _).le ?_
  exact (add_le_add hsq ht).trans (by norm_num)

theorem interval_trials (E : Weeks k l₀ m) (hl : 2*R ≤ l₀+1) (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n) (hd : 1 ≤ d) (hd' : d ≤ m+1)
    (B : Calendar τ l₀ d) (hacc : Accuracy s r q V d (B.layersᶜ).card)
    (hsep : Split R I W J) (hr : 1 ≤ R) (hs : 0 ≤ q) (hs' : 2*q ≤ R)
    (hc : ∀ i ∈ I, (W i).card ≤ V) (test : ∀ i, Clock τ (W i) → Prop)
    (ht : ∀ i ∈ I, TrialBound (H.bell_estimate hn hd).1 q (test i)) :
    (particles L K n m).massOn (localRate r w h) univ
      (fun A => flag (∀ i ∈ I, ¬ E.pass (E.book B) (J i) hk hL (W i) (test i) A)) ≤
      2 * Real.exp (I.card * (2-q)) * (particles L K n m).partition (localRate r w h) univ :=
  ((H.thin hL hh).interval_windows E B hd hk hd' hsep hr hl hs hs'
    (fun i A => ¬((portion (E.book B) (J i)).grid hk hL n (W i)).accepts (test i) A)
    (fun i hi => H.interval_free E (J i) hk hL hh hn hd (hc i hi) B hacc (test i) (ht i hi))
    (fun i hi => H.interval_ban E (J i) hn hd (hc i hi) B hacc)
    (fun i hi => H.interval_small E (J i) hn' (hc i hi) B hacc)).simultaneous
    (fun _ hA hf i hi => E.local_fail B (J i) hk hL hA (hf i hi))

end MeshSize
namespace Timing
variable (H : Timing s r q V Q b d l₀ w)
include H

theorem interval_simultaneous (E : Weeks k l₀ m) (hl : 2*R ≤ l₀+1) (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n)
    (hsep : Split R I W J) (hr : 1 ≤ R) (hs : 0 ≤ q) (hs' : 2*q ≤ R)
    (hc : ∀ i ∈ I, (W i).card ≤ V) (test : ∀ i, Clock (Fin Q × Fin b) (W i) → Prop)
    (ht : ∀ i ∈ I, TrialBound (H.rate hn) q (test i)) :
    (particles L K n m).massOn (localRate r w h) univ
      (fun A => flag (∀ i ∈ I, ¬ E.pass (E.book H.blocks.calendar) (J i) hk hL (W i) (test i) A)) ≤
      2 * Real.exp (I.card * (2-q)) * (particles L K n m).partition (localRate r w h) univ :=
  H.mesh.interval_trials E hl hk hL hh hn hn' H.blocks.margin (by have := H.blocks.width; have := E.lower; omega)
    H.blocks.calendar (by rw [H.blocks.off]; exact H.accuracy) hsep hr hs hs' hc test ht


end Timing
end Mott
