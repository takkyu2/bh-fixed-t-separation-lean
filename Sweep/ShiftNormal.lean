module

public import Sweep.ShiftAgree

/-! # Spatial comparison on the physical torus outside the explicit exceptional events -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


def outerAt (ℓ : Layout H) (k N M l : ℕ) :=
  3*((ℓ.b^l+1)*H) + 4 * travelBound k N M (inRadius ℓ) + 2

def comparisonCost (ℓ : Layout H) (k N M l J : ℕ) :=
  2*(routeCost J (outerAt ℓ k N M l))^3

structure RouteSizes (ℓ : Layout H) (k N M l J m₀ L : ℕ) (η : ℝ) : Prop where
  below : ℓ.n ≤ l
  above : l ≤ ℓ.d
  room : 2*(scope m₀ (rangeIn ℓ k N M)+40*ℓ.b^ℓ.n) < ℓ.b^l
  sites : Mott.Patch.width (rangeIn ℓ k N M)^3 * J ≤ m₀
  fits : 2 * scope m₀ (rangeIn ℓ k N M) ≤ L
  area : Mott.Patch.width (outerAt ℓ k N M l+1) ≤ L
  probes : (Mott.Patch.width (rangeIn ℓ k N M):ℝ)^3 ≤ η * (L:ℝ)^3

variable [Fintype τ] {P : Finset (activeFilm B)} {η : ℝ}

omit [NeZero (3*H)] in
theorem established_normal (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i)))) (hz : ℓ.zoned L)
    (hs : RouteSizes ℓ k N M l J m₀ L η) (hη : 0 < η)
    (he : ∀ off, B.established h α ha g off ℓ (week (k+1) N M * F) c)
    (hJ : Crowded (Wind.Resolvent.place B.chart.site (activeFilm B)) J)
    (hf : briefAt (smallCircuit B π) (Wind.Resolvent.mesh ((smallCircuit B π).run c) P) c F) :
    ¬ outlier (smallCircuit B π) η (Wind.Resolvent.place B.chart.site (activeFilm B))
      (comparisonCost ℓ k N M l J) m₀ c (Wind.Resolvent.mesh ((smallCircuit B π).run c) P) := by
  let i : ℓ.Index l := 0
  let ℓ' := ℓ.crop hs.below i
  have hr : margins ℓ' (scope m₀ (rangeIn ℓ' k N M)) := hs.room
  have h₁ : rangeIn ℓ' k N M ≤ rangeOut ℓ' k N M + 1 := by
    have h' := hr.enough
    unfold scope at h'
    unfold rangeOut
    omega
  have h₂ : Mott.Patch.width (rangeOut ℓ' k N M+1) ≤ L := hs.area
  have h₃ : Mott.Patch.width (rangeIn ℓ' k N M) ≤ L := by
    unfold Mott.Patch.width at *
    omega
  have hb : (smallCircuit B π).Built :=
    compressed_built _ (B.contacts.built _) (active_contacts B π)
  have hh := B.established_agree h α ha g hcal ho (hz.crop hs.above hs.below i)
    hr h₃ hs.sites hs.fits
    (fun δ => B.established_crop h α ha g δ (he δ) hs.above hs.below i) hJ hf
  exact agreement.normal hb rfl (active_embedding B ha.follows) hJ h₁ h₂ hh hη hs.probes

end Book
end Mott
