module

public import Sweep.ViewerWindow

/-! # Probability of failure of the two-box observation test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {p C J : ℕ} {v₀ g : ℝ}

variable (hp : P.audited p C J v₀ g n i) (hq : Q.audited p C J v₀ g n i)
  {q D e o : ℕ} {δ η ε c T ξ : ℝ}


def badRate (t : ℕ) := 5/(t:ℝ)^950
def matchRate (t e : ℕ) := badRate t + badRate t + 8/(e:ℝ)^1000

include hp in
theorem audited.fail (ht : Wide a C m w 5000000 t) (hj : j ≤ t) (hl : t^5000000 ≤ L) :
    (P.root n).event (fun x => ¬P.clearAt j t x) ≤ badRate t := by
  have he : (1:ℝ) ≤ t := Nat.one_le_cast.mpr ht.pos
  have hb := (pow_le_pow_right₀ he (by decide : 950 ≤ 970)).trans
    ((Wide.from_room ht.pos hl).trans (le_self_pow₀ P.hi.mass.side (by decide : 12 ≠ 0)))
  refine ((P.root n).event_mono ?_).trans (((P.root n).event_or _ _).trans
    ((add_le_add (P.glitch_paid (P.access_of_family hp.2.2.2.1) hp.2.1 ht hj hl)
      ((P.exceptional_root hp.2.1).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hb))).trans_eq ?_))
  · intro x _ hx
    exact or_iff_not_imp_left.mpr fun hg h => hx ⟨h,hg⟩
  rw [← add_div,badRate]
  norm_num

def inView (D : Finset (Spatial.Survey R K n m)) (x : Root τ L K n m d) :=
  ∃ hd : width R ≤ L, record hd x ∈ D

omit [DecidableEq τ] in
theorem view_iff (hl : width R ≤ L) (D : Finset (Spatial.Survey R K n m)) :
    (fun x : Root τ L K n m d => record hl x ∈ D) = inView D :=
  funext fun _ => propext ⟨fun h => ⟨hl,h⟩,fun ⟨_,h⟩ => h⟩

omit [DecidableEq τ] in
theorem view_decided (D : Finset (Spatial.Survey R K n m)) :
    Decided R (τ:=τ) (d:=d) (fun _ _ x => inView D x) := by
  intro L M _ _ hl hm x y h hx
  obtain ⟨_,hx⟩ := hx
  exact ⟨hm,h ▸ hx⟩

end Mott.Scene.Trial
