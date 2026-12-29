module

public import Sweep.GatherEstimate

/-! # Swapping the interior while retaining an arbitrary exterior observable -/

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




def Exterior (B : Finset α) (w : Toss ι → ℝ) :=
  ∀ c d, mesh (D.run c) B = B → (∀ u, u ∉ B → D.run c u = D.run d u) → w c = w d

theorem remix_other (hb : D.Built) (c d : Toss ι) :
    let A := changeSet D B
    mesh (D.run (mix A c d)) P = B ∧ mesh (D.run (mix A d c)) U = B ↔
      mesh (D.run c) U = B ∧ mesh (D.run d) P = B := by
  let A := changeSet D B
  have hh (a b : Toss ι) : mix A (mix A a b) (mix A b a) = a := by
    funext i; by_cases h : i ∈ A <;> simp [mix,h]
  have hi {c d : Toss ι} {P U : Finset α}
      (hc : mesh (D.run c) U = B) (hd : mesh (D.run d) P = B) :
      mesh (D.run (mix A c d)) P = B :=
    mesh_same hd fun y hy => by
      rw [show A = changeSet D B from rfl,
        change_values D hb (mesh_invariant (closed hc)) (mesh_invariant (closed hd)),ite_eq_left hy]
  refine ⟨fun ⟨hc,hd⟩ => ?_,fun ⟨hc,hd⟩ => ⟨hi hc hd,hi hd hc⟩⟩
  simpa only [show changeSet D B = A from rfl,hh] using And.intro (hi hc hd) (hi hd hc)

theorem exterior_product (hb : D.Built) {w : Toss ι → ℝ} (hw : Exterior D B w) (P U : Finset α) :
    let C := (fair ι).law
    let f := fun c => flag (mesh (D.run c) P = B)
    let g := fun c => flag (mesh (D.run c) U = B)
    C.eval (fun c => w c * f c) * C.eval g =
      C.eval f * C.eval (fun c => w c * g c) := by
  dsimp only
  rw [mul_comm ((fair ι).law.eval (fun c => flag (mesh (D.run c) P = B)))]
  refine mix_eval (changeSet D B) _ _ _ _ fun c d => ?_
  have hh := remix_other D (B := B) (P := P) (U := U) hb c d
  dsimp only at hh
  by_cases h : mesh (D.run c) U = B ∧ mesh (D.run d) P = B
  · obtain ⟨hc,hd⟩ := h
    obtain ⟨h₁,h₂⟩ := hh.mpr ⟨hc,hd⟩
    have he : w (mix (changeSet D B) c d) = w c :=
      hw _ _ (mesh_invariant (closed h₁)) fun z hz => by
        rw [change_values D hb (mesh_invariant (closed hc)) (mesh_invariant (closed hd)),ite_eq_right hz]
    rw [flag_one hc,flag_one hd,flag_one h₁,flag_one h₂,he]
  have h' := mt hh.mp h
  rw [not_and_or] at h h'
  rcases h with hc|hd <;> rcases h' with hl|hr <;>
    simp only [flag, *,ite_false,zero_mul,mul_zero]

theorem lost_source (hz : z ∈ B) (f : Perm α) (P : Finset α) :
    lost f B P (source z) = flag (mesh f (insert z P) = B) - flag (mesh f P = B) := by
  by_cases he : mesh f P = B
  · have hn : ¬One f B P := fun h => h.1 he
    rw [lost,ite_eq_right hn,add_live (show z ∈ mesh f P by rwa [he]),sub_self]
  rw [flag_zero he,sub_zero]
  by_cases ha : One f B P
  · simp only [lost,ite_eq_left ha,source,sum_ite_eq',one_insert ha,flag]
  have hn : mesh f (insert z P) ≠ B := fun h => ha ⟨he,z,h⟩
  rw [lost,ite_eq_right ha,flag_zero hn]

end Mott.Wind.Resolvent
