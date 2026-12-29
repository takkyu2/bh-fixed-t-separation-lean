module

public import Sweep.FilmOrigin

/-! # Pointwise characterization of an observable read from a film window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Full Spatial
variable {τ : Type} {L K n m d : ℕ} [NeZero K] [NeZero L] [Fintype τ] {r w ρ : ℝ}
  {B : Book τ L K n m (L^3) d} {cal : Calendar τ m d}
  (hr : 0 ≤ r) (hw : 0 ≤ w) (hp : 0 < ρ) (hu : ρ ≤ 1/2)

variable (cal : Calendar τ m d) (hk : 2 ≤ K) (hl : 3 ≤ L) (hs : L^3 ≤ K)
  {s : ℝ} (U : MeshSize s r w m)

open Patch
variable {R : ℕ} (hd : width R ≤ L)

abbrev Field (τ : Type) (K n m d : ℕ) [NeZero K] [Fintype τ] :=
  ∀ (L : ℕ) [NeZero L], Root τ L K n m d → ℝ


def ReadsAt (R : ℕ) (F : Field τ K n m d) :=
  ∀ {L M : ℕ} [NeZero L] [NeZero M] (hl : width R ≤ L) (hm : width R ≤ M)
    (x : Root τ L K n m d) (y : Root τ M K n m d),
    record hl x = record hm y → F L x = F M y

def localValue (F : Field τ K n m d) (z : Spatial.Survey R K n m) (v : ℝ) :=
  ∃ L : ℕ, ∃ _ : NeZero L, ∃ (hl : width R ≤ L) (x : Root τ L K n m d),
    record hl x = z ∧ F L x = v

def decoder (F : Field τ K n m d) (z : Spatial.Survey R K n m) :=
  if h : ∃ v, localValue F z v then h.choose else 0

theorem decode {F : Field τ K n m d} (h : ReadsAt R F) (x : Root τ L K n m d) :
    decoder F (record hd x) = F L x := by
  have he : ∃ v, localValue F (record hd x) v :=
    ⟨_,L,inferInstance,hd,x,rfl,rfl⟩
  rw [decoder,dite_eq_left he]
  obtain ⟨M,hM,hm,y,hy,hv⟩ := he.choose_spec
  exact hv.symm.trans (h hm hd y x hy)

theorem decoder_le {F : Field τ K n m d} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ (L : ℕ) [NeZero L] (_hl : width R ≤ L) (x : Root τ L K n m d), |F L x| ≤ b)
    (z : Spatial.Survey R K n m) : |decoder F z| ≤ b := by
  unfold decoder
  split
  · rename_i e
    obtain ⟨M,hM,hm,y,_,hv⟩ := e.choose_spec
    rw [← hv]
    exact hf M hm y
  rwa [abs_zero]

include U in
theorem eval_local {F : Field τ K n m d} (h : ReadsAt R F) :
    (rooted hr hw hp hu cal hk hl hs n).eval (F L) =
      listen hr hw hd hk cal (decoder F) := by
  rw [← rooted_read hr hw hp hu cal hk hl hs U]
  exact Weighted.eval_congr _ fun x _ => (decode hd h x).symm

end Mott.Scene
