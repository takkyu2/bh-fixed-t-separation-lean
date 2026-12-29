module

public import Sweep.BraidReach

/-! # Bounding the change of every incoming charge by the two displaced prefixes -/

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
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}




theorem fixed_signal (he : FlipAt f g a b) (hx : x ∈ P)
    (ha : a ∈ Mott.Marks.start f P n x) (hb : Arc f P y b) (hn : x ≠ y) (q : α → ℝ) :
    signal g P q a = signal f P q a := by
  obtain ⟨k,_,hr,ht⟩ := start_mem.mp ha
  obtain ⟨hg,hh⟩ := reach_flip he hx hr ht hb hn
  conv_lhs => rw [← ht,← hh k le_rfl,path_signal hx hg]
  rw [← ht,path_signal hx hr]
  exact sum_congr rfl fun i hi => congrArg q (hh i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem signal_step (hz : z ∈ mesh f P) (q : α → ℝ) :
    signal f P q z = (if z ∈ P then 0 else signal f P q (f.symm z)) + q z := by
  rw [signal,step hz,flag_one rfl,mul_one]; rfl

theorem input_shift (he : FlipAt f g a b)
    (ha : signal g P q a = signal f P q a) (hb : signal g P q b = signal f P q b)
    (hz : |signal g P q z - signal f P q z| ≤ |signal f P q a| + |signal f P q b|) :
    |signal g P q (g.symm (f z)) - signal f P q z| ≤ |signal f P q a| + |signal f P q b| := by
  by_cases h : z = a
  · rw [h,← he.second,symm_apply_apply,hb,abs_sub_comm]; exact abs_sub _ _
  by_cases h' : z = b
  · rw [h',← he.first,symm_apply_apply,ha]; exact abs_sub _ _
  rw [← he.other z h h',symm_apply_apply]
  exact hz

theorem signal_shift (he : FlipAt f g a b) (hm : mesh f P = mesh g P)
    (ha : signal g P q a = signal f P q a) (hb : signal g P q b = signal f P q b)
    (hz : z ∈ mesh f P) :
    |signal g P q z - signal f P q z| ≤ |signal f P q a| + |signal f P q b| := by
  obtain ⟨u,hu⟩ := (mem_mesh.mp hz).arc
  clear hz
  induction hu with
  | start hu =>
    have ht := marked f P hu
    rw [signal_step (hm ▸ ht),signal_step ht,ite_eq_left hu,ite_eq_left hu,sub_self,abs_zero]
    positivity
  | @pass w hw hn ih =>
    have ht := mem_mesh.mpr (hw.pass hn).live
    rw [signal_step (hm ▸ ht),signal_step ht,ite_eq_right hn,ite_eq_right hn,symm_apply_apply,
      add_sub_add_right_eq_sub]
    exact input_shift he ha hb ih

theorem charge_shift (he : FlipAt f g a b) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (ha : a ∈ Mott.Marks.start f P n x) (hb : b ∈ Mott.Marks.start f P n y)
    (hz : z ∈ P) (q : α → ℝ) :
    |arc g P q z - arc f P q z| ≤ |signal f P q a| + |signal f P q b| := by
  have hf := fixed_signal he hx ha (has_arc hy hb) hn q
  have hg := fixed_signal he.swap hy hb (has_arc hx ha) hn.symm q
  have hm := crossed_mesh he (has_arc hx ha) (has_arc hy hb) hn (Subset.refl P)
  have ht : f.symm z ∈ mesh f P := (closed rfl _).mp (by rw [apply_symm_apply]; exact marked f P hz)
  have hh := input_shift he hf hg (signal_shift he hm hf hg ht)
  rw [apply_symm_apply] at hh
  rw [← entry_eq (f := g) rfl hz,← entry_eq (f := f) rfl hz]
  exact hh

end Mott.Wind.Resolvent
