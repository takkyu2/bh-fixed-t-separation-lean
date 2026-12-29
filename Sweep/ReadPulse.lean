module

public import Sweep.ReadMap

/-! # Filling the exterior of a box preserves every registered exchange candidate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}

variable (e : Site L ↪ Site M) [NeZero L]


omit [NeZero K] in
theorem row_congr {a b : ℕ} (ha : a < K+1) (hb : b < K+1)
    (f g : ℕ → Site M) (h : a = b) (he : ∀ i, f i = g i) :
    (⟨⟨a,ha⟩,fun i => f i.val⟩ : Row (Site M) K) =
      ⟨⟨b,hb⟩,fun i => g i.val⟩ := by
  subst b
  rw [funext he]

omit [NeZero L] in
theorem pulse_map (hk : 2 ≤ K) (x y : Site L) (t : Stamp n m) (g k : ℕ) :
    fill e ((pulse x y t g k).film hk) = (pulse (e x) (e y) t g k).film hk := by
  have he (u : Site L) (z : Stamp n m) :
      (pulse (e x) (e y) t g k).count z (e u) = (pulse x y t g k).count z u := by
    unfold Trip.count
    exact if_congr Iff.rfl (if_congr e.injective.eq_iff rfl
      (if_congr e.injective.eq_iff rfl rfl)) rfl
  have hf (u : Site L) (z : Stamp n m) (i : ℕ) :
      (pulse (e x) (e y) t g k).sendTo z (e u) i =
        e ((pulse x y t g k).sendTo z u i) := by
    unfold Trip.sendTo
    rw [apply_ite e,apply_ite e]
    exact if_congr (and_congr Iff.rfl (and_congr e.injective.eq_iff Iff.rfl)) rfl
      (if_congr (and_congr Iff.rfl (and_congr e.injective.eq_iff Iff.rfl)) rfl rfl)
  funext j i u
  by_cases hu : u ∈ Set.range e
  · obtain ⟨u,rfl⟩ := hu
    rw [fill,layer_at]
    exact row_congr _ _ (fun j' => e ((pulse x y t g k).sendTo (j,i) u j'))
      ((pulse (e x) (e y) t g k).sendTo (j,i) (e u)) (he _ _).symm (fun j' => (hf _ _ j').symm)
  rw [fill,layer_away e _ hu]
  have hx := Patch.away_ne e hu x
  have hy := Patch.away_ne e hu y
  refine row_congr _ _ (fun _ => u) ((pulse (e x) (e y) t g k).sendTo (j,i) u) ?_ ?_
  · simp [Trip.count,pulse,Ne.symm hx,Ne.symm hy]
  intro z; simp [pulse,Trip.sendTo,hx,hy]

theorem gate_map (hk : 2 ≤ K) (cal : Calendar τ m d) (A : FilmBag L K n m)
    (t : Stamp n m) (x y : Site L) :
    GateAt hk cal (A.map (embed e K n m)) t (e x) (e y) ↔ GateAt hk cal A t x y := by
  refine exists_congr fun a => exists_congr fun v => and_congr_right' ?_
  dsimp only
  rw [← pulse_map,support_at e _ t x,← embed_apply,Finset.mem_map']

end Mott.Spatial
