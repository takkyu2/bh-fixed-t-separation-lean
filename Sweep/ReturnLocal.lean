module

public import Sweep.ReturnAway
public import Sweep.ReturnRelay

/-! # Coincidence of the physical opening and the section exchange away from the ends -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}
variable {t : β → Site L} {δ k : ℕ}

variable {K : ℕ} {D' : Switches ι α} {P' : Finset α}


namespace AlignedAt
variable (h : AlignedAt D E Z W σ u v s t c δ)
include h

omit [Fintype β] in
theorem retained (he : Embedded D s q₃) (hf : farBoth (s x) (s y) (exclusion δ K) o)
    (hc : mesh ((redirect D (swap x y)).run c) P = B)
    (z : α) (hz : separation o (s z) ≤ K) : z ∈ relay Z u c B ↔ z ∈ B := by
  rw [mem_relay]
  apply stay hc
  apply Arc.same (P := levelSet Z)
  apply (h.physical.trail c z).transfer
  intro l hl
  have ha := Z.injective ((h.physical.trail c l).unique hl)
  have h₁ := h.actual l
  rw [ha] at h₁
  have h₂ := h.actual z
  rw [sep_symm] at h₂
  have hu := sep_triangle o (s z) (s (Z (u c z)))
  have hv := sep_triangle o (s (Z (u c z))) (s l)
  exact (remote_step (D' := redirect D (swap x y)) he.1 (fun d => rfl)
    (hf.weaken (by unfold exclusion; omega : K+2*δ+1 ≤ exclusion δ K)) c l (.inl (by omega))).symm

omit [Fintype β] in
theorem coincide (he : Embedded D s q₃) (hf : farBoth (s x) (s y) (exclusion δ K) o)
    (hc : mesh ((redirect D (swap x y)).run c) P = B)
    (ha : a = outlet D σ u c x) (hb : b = outlet D σ u c y) :
    Coincide (redirect D (swap (Z a) (Z b))) (redirect D (swap x y))
      (relay Z u c B) B s o K := by
  subst a b
  have ht := (h.remote_labels he hf).weaken (by omega : K+1 ≤ K+δ+1)
  have hh := hf.weaken (by unfold exclusion; omega : K+1 ≤ exclusion δ K)
  refine ⟨remote_short he.1 (fun d => rfl) ht,remote_short he.1 (fun d => rfl) hh,
    ?_,h.retained he hf hc⟩
  intro d z hz
  exact (remote_step (D' := redirect D _) he.1 (fun _ => rfl) ht d z (.inl hz)).trans
    (remote_step (D' := redirect D _) he.1 (fun _ => rfl) hh d z (.inl hz)).symm

theorem rewired {E' : Switches ι β} (he : Embedded D s q₃)
    (hf : farBoth (s x) (s y) (exclusion δ K) o)
    (ha : a = outlet D σ u c x) (hb : b = outlet D σ u c y)
    (hg : ∀ d, E'.run d = swap (W a) (W b) * E.run d) :
    NearAlignment (redirect D (swap (Z a) (Z b))) E' Z W (crossed σ a b) u v s t c δ o K := by
  refine ⟨h.physical.rewire (fun _ => rfl),h.virtual.rewire hg,
    h.distinct,h.actual,h.unfolded,h.start,remote_short h.step hg ?_⟩
  rw [h.start,h.start,ha,hb]
  exact (h.remote_labels he hf).weaken (by omega)

end AlignedAt

end Mott.Wind.Resolvent
