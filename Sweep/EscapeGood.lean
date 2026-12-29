module

public import Sweep.EscapeTrace
public import Sweep.OuterBound

/-! # Uniform error probability for adding two pins after inspecting the sample -/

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




def unsafeSample (η : ℝ) (s : α → Site L) (Q m F : ℕ) (a : Toss ι × Toss α) :=
  unsafeOpening D η s Q m F a.1 ∨ ¬briefAt D (kept D a) a.1 F ∨
    ¬ordinary (D.run a.1) (marks a.2) F

omit [NeZero L] in
theorem unsafe_rate (hr : ∀ z, S.p z = η) (hp : 0 < η) (hu : η ≤ 1/2)
    (s : α → Site L) (Q m F : ℕ) :
    (blend ι S).event (unsafeSample D η s Q m F) ≤ openingRisk D η s Q m F := by
  unfold unsafeSample openingRisk
  refine ((blend ι S).event_or _ _).trans (add_le_add ?_ ?_)
  · rw [Weighted.event_flag,blend,Weighted.paired_eval]
    simp only [Weighted.eval_const,S.total,mul_one]
    exact (Weighted.event_flag _ _).symm.le
  rw [Weighted.event_flag,blend,Weighted.paired_eval]
  refine (fair ι).law.eval_upper (Coins.total _) fun c _ => ?_
  unfold kept
  rw [← Weighted.event_flag]
  exact (S.law.event_or _ _).trans ((add_le_add (no_long_miss D S hr hp (by linarith) c F)
    (long_interval S hr hp hu (D.run c) F)).trans_eq (add_mul _ _ _).symm)

omit [NeZero L] [Fintype ι] in
theorem safe_open (a : Toss ι × Toss α) (ha : ¬unsafeSample D η s Q m F a)
    (hp : marks a.2 ⊆ P) : openGood D s Q m P a.1 := by
  unfold unsafeSample at ha
  push Not at ha
  refine of_not_not fun hn => ha.1 ⟨P,?_,?_,.inr hn⟩
  · intro z hz
    exact ha.2.1 z fun h => hz (mem_mesh.mpr ((mem_mesh.mp h).mono hp))
  intro y _
  obtain ⟨B,hB,hy⟩ := fragment_at (D.run a.1) (marks a.2) y
  refine (card_le_card (fragment_bound hB hy hp)).trans ?_
  rcases fragment_cases hB with ⟨u,hu,rfl⟩|hd
  · exact ha.2.2 _ hu
  rw [← identify (mem_filter.mp hd).1 hy]
  exact ha.2.1 y fun h => disjoint_left.mp (dark_off hd) h hy

theorem dark_target (hx : x ∉ mesh f P) (hz : z ∈ loop f x) :
    nextPin f (insert x (insert z P)) x = z := by
  have hl : x ∈ mesh f (insert z P) :=
    mem_mesh.mpr ⟨z,mem_insert_self _ _,(mem_loop.mp hz).symm⟩
  refine (mem_insert.mp (next_mem_pins hl)).resolve_right ?_
  intro h
  exact hx (covers (marked f P h) (next_same _ _ _).symm)

theorem dark_close (hx : x ∉ mesh f P) (hz : z ∈ loop f x) :
    mesh (swap x z * f) P = mesh f P := by
  refine mesh_same rfl fun u hu => ?_
  have ht := (closed (f := f) (P := P) rfl u).mpr hu
  change f u = swap x z (f u)
  symm
  refine swap_apply_of_ne_of_ne (fun h => hx (h ▸ ht))
    (fun h => hx (covers (h ▸ ht) (mem_loop.mp hz).symm))

end Mott.Wind.Resolvent
