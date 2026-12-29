module

public import Sweep.EscapeLong

/-! # A remote endpoint lies in the core of its reconnected network -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




omit [Fintype α] [Fintype ι] [NeZero L] in
theorem gap_detached (hf : Embedded D s q₃) (hd : t^2 + 1 ≤ separation (s z) (s x))
    (hx : x ∉ C) (hz : z ∈ C) (c : Toss ι) :
    Detached (live (redirect D (swap x z)) C c) (place s C) ⟨z,hz⟩ t := by
  let H := redirect D (swap x z)
  have h (i j : C) (hij : live H C c i j ≠ 0) : ∃ w, H.run w i = j.val := by
    by_contra! hh
    simp [live,wire,hh] at hij
  constructor
  · intro i j hij hn
    obtain ⟨w,hw⟩ := h i j hij
    have he := gap_facts D hf hd w i.val (fun ht => hx (ht ▸ hw.symm ▸ j.property))
    change separation (s i) (s j) ≤ 1
    rw [← hw]
    exact he.1 (fun hh => hn (Subtype.ext (hw.symm.trans hh)))
  intro i hij
  obtain ⟨w,hw⟩ := h i ⟨z,hz⟩ hij
  have he := gap_facts D hf hd w i.val (fun ht => hx (ht ▸ hw.symm ▸ hz))
  exact he.2 hw

theorem gap_source (hb : D.Built) (hs : Covers D S) (hc : mesh (D.run c) P = B)
    (hr : ∀ y, S.p y = r) (hi : Isolated D B C c) (hz : z ∈ C) :
    kernelTrace D S B (source z) = renewalMatrix D S C ⟨z,hz⟩ ⟨z,hz⟩ - 1 := by
  have hu : kernelTrace D S (B \ C) (source z) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have hn : y ≠ z := fun h => (mem_sdiff.mp hy).2 (h ▸ hz)
    rw [source,ite_eq_right hn,zero_mul]
  rw [trace_add D S hs hb hc hr hi,hu,zero_add,← live_trace D S hs (mesh_invariant hi.2.1)]
  have he (y : C) : datum C (source z) y = if y = ⟨z,hz⟩ then 1 else 0 := by
    simp only [← Subtype.val_inj,datum,source]
  simp only [he,ite_mul,one_mul,zero_mul,sum_ite_eq',ite_eq_left (mem_univ _)]

theorem gap_trace (hf : Embedded D s q₃) (hb : D.Built)
    (hd : t^2 + 1 ≤ separation (s z) (s x)) (hm : m ≤ t^2) (ht : 1 ≤ t)
    (hn : window Q L ≤ 2^N) (hr : ∀ y, S.p y = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hs : Covers (redirect D (swap x z)) S)
    (hc : mesh ((redirect D (swap x z)).run c) P = B) (hx : x ∉ B) (hz : z ∈ B)
    (hg : let H := redirect D (swap x z)
          let A := corePart H m B
          A = ∅ ∨ ∃ b, Compare (live H A c) (place s A) b Q) :
    kernelTrace (redirect D (swap x z)) S B (source z) ≤ returnFee L Q N t r := by
  let H := redirect D (swap x z)
  let A := corePart H m B
  have hb' := redirect_built D hb (swap x z)
  have hi := core_isolated H hc m
  have hz' : z ∈ A := by
    by_contra hz'
    have he := (gap_long D hf hd hc hx hz).trans (short_excluded H hc (mem_sdiff.mpr ⟨hz,hz'⟩))
    omega
  rcases hg with he|⟨b,hg⟩
  · exact False.elim ((nonempty_iff_ne_empty.mp ⟨z,hz'⟩) he)
  have ha := mesh_invariant hi.2.1
  have hl := gap_detached D hf hd (fun hy => hx (hi.1 hy)) hz' c
  have hv := hg.remote_return (live_markov H hb' ha) hl ht hn
    (renewal_matrix H S hs hb' ha hr) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hv
  exact (gap_source H S hb' hs hc hr hi hz').trans_le hv

end Mott.Wind.Resolvent
