module

public import Sweep.Model

/-! # Axis transpositions preserve configurations and all rates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.AxisSwap
set_option synthInstance.maxSize 512


variable (i j : Axis)
local notation "τ" => Equiv.swap i j


variable {L n : ℕ}

def site (x : Site L) : Site L := x ∘ τ

theorem site_inv : Function.Involutive (site i j (L:=L)) := by
  intro x
  funext k
  simp [site]

def pointPerm (L : ℕ) : Equiv.Perm (Site L) :=
  Function.Involutive.toPerm _ (site_inv i j)

def config (x : Config L) : Config L := site i j ∘ x

theorem config_inv : Function.Involutive (config i j (L:=L)) := by
  intro x
  funext a
  exact site_inv i j (x a)

theorem occ_eq (x : Config L) (a : Site L) :
    occ (config i j x) (site i j a) = occ x a := by
  simp only [occ,config,Function.comp_apply,(site_inv i j).injective.eq_iff]

theorem pairs_eq (x : Config L) : pairs (config i j x) = pairs x := by
  unfold pairs
  conv_lhs => rw [← Equiv.sum_comp (pointPerm i j L)]
  exact sum_congr rfl fun a _ => by
    rw [show pointPerm i j L a = site i j a from rfl, occ_eq]

def edge (e : Edge L) : Edge L := (site i j e.1,τ e.2.1,e.2.2)
def event (e : Event L) : Event L := e.map fun p => (edge i j p.1,p.2)

theorem event_inv : Function.Involutive (event i j (L:=L)) := by
  rintro (_ | ⟨⟨x,k,b⟩,a⟩)
  · rfl
  simp [event,edge,site_inv i j x]

theorem ahead_eq (x : Site L) (k : Axis) :
    ahead (site i j x) (τ k) = site i j (ahead x k) := by
  funext l
  by_cases hl : l = τ k
  · subst l
    simp [site,ahead]
  · have h : τ l ≠ k := fun e => hl (by rw [← e]; simp)
    simp [site,ahead,Function.update_of_ne,hl,h]

theorem src_eq (e : Edge L) : src (edge i j e) = site i j (src e) := by
  rcases e with ⟨a,k,(_|_)⟩ <;> simp [edge,src,ahead_eq]

theorem dst_eq (e : Edge L) : dst (edge i j e) = site i j (dst e) := by
  rcases e with ⟨a,k,(_|_)⟩ <;> simp [edge,dst,ahead_eq]

theorem rate_eq (v g : ℝ) (x : Config L) (e : Event L) :
    rate v g (config i j x) (event i j e) = rate v g x e := by
  rcases e with _ | ⟨e,a⟩
  · simp [event,rate,pairs_eq]
  · simp [event,rate,config,src_eq,(site_inv i j).injective.eq_iff]

theorem advance_eq (x : Config L) (e : Event L) :
    advance (config i j x) (event i j e) = config i j (advance x e) := by
  rcases e with _ | ⟨e,a⟩
  · rfl
  funext b
  by_cases h : b = a <;> simp [event,advance,config,h,dst_eq]

end Sweep.AxisSwap
