module
public import Gluing
import Mathlib.Tactic.Linarith

namespace Quadripartite
noncomputable section
open Classical Finset
variable {n : Nat} (G : Graph n)

@[expose] public def reverseEdge (e : G.Edge) : G.Edge :=
  ⟨(e.val.2.2.1,e.val.2.2.2,e.val.1,e.val.2.1), by
    rw [G.symm]; exact e.property⟩

private theorem distinct (e : G.Edge) : e.val.1 ≠ e.val.2.2.1 := by
  intro he
  have h := e.property
  rw [he, G.within] at h
  contradiction

private theorem swapped (e : G.Edge) :
    fiber G e 2 = insert (reverseEdge G e) ((fiber G e 0).erase e) := by
  ext a
  simp only [fiber, mem_filter, mem_univ, true_and, mem_insert, mem_erase,
    show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, ite_false, ite_true,
    Subtype.ext_iff, reverseEdge]
  grind

private theorem fiberSwapSum (u : G.Edge → ℝ) (e : G.Edge) :
    ∑ a ∈ fiber G e 2, u a = (∑ a ∈ fiber G e 0, u a) - u e + u (reverseEdge G e) := by
  have h : reverseEdge G e ∉ fiber G e 0 := by
    simp [fiber, reverseEdge, distinct G e]
  have hm : e ∈ fiber G e 0 := by simp [fiber]
  rw [swapped, sum_insert (by simp [h]), ← add_sum_erase _ u hm]
  linarith

public theorem coupling_symmetry {u : G.Edge → ℝ} {d : ℝ}
    (m : HasMargins (families G) u (fun _ => d)) (e : G.Edge) :
    u (reverseEdge G e) = u e := by
  have h := m (e,2)
  have k := m (e,0)
  simp only [families, fiberSwapSum] at h k
  linarith

#print axioms coupling_symmetry
end
end Quadripartite
