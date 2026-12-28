module

public import Quadripartite
public import Repair
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets

namespace Quadripartite
@[expose] public section
noncomputable section
open Classical Finset

variable {n : Nat} (G : Graph n)
abbrev Graph.Edge (G : Graph n) :=
  {e : Part × Fin n × Part × Fin n // G.adj e.1 e.2.1 e.2.2.1 e.2.2.2 = true}
abbrev Graph.Copy (G : Graph n) := {t : Tuple4 n // G.Clique t}

def incidence (t : G.Copy) (e : G.Edge) : ℝ :=
  if t.val e.val.1 = e.val.2.1 ∧ t.val e.val.2.2.1 = e.val.2.2.2 then 1 else 0

theorem decompose_of_load (w : G.Copy → ℝ) (hn : ∀ t, 0 ≤ w t)
    (he : loads (incidence G) w = fun _ => 1) : G.Decomposes ℝ := by
  let L := (univ : Finset G.Copy).toList.map (fun t => (t.val,w t))
  refine ⟨L,?_,?_⟩
  · intro p hp
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨t.property,hn t⟩
  · intro i x j y h
    have H := congrFun he (⟨(i,x,j,y),h⟩ : G.Edge)
    unfold load L
    rw [List.map_map, Finset.sum_map_toList]
    refine Eq.trans ?_ H
    unfold loads
    apply Finset.sum_congr rfl
    intro t _
    simp [incidence,Function.comp_apply,ite_mul]

/-- Reduction only. The coupling construction is a hypothesis here. -/
theorem decompose_of_repair (K : Set (G.Edge → ℝ)) (hk : IsCompact K)
    (hne : K.Nonempty) (U : G.Copy → ℝ)
    (construct : ∀ m ∈ K, ∃ w ∈ Set.Icc (0 : G.Copy → ℝ) U, ∃ p ∈ K,
      ∀ e, loads (incidence G) w e - 1 = m e - p e) : G.Decomposes ℝ := by
  obtain ⟨w,hw,eq⟩ := realize (incidence G) U K hk hne (fun _ => 1) construct
  exact decompose_of_load G w hw.1 eq

#print axioms decompose_of_repair
end
end
end Quadripartite
