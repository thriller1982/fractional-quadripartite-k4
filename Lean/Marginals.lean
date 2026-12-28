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

@[expose] public def vertexMass (w : G.Copy → ℝ) (i : Part) (x : Fin n) :=
  ∑ t, if t.val i = x then w t else 0

private theorem fiberLoad (w : G.Copy → ℝ) (e : G.Edge) (k : Fin 3) (hk : k ≠ 2) :
    ∑ a ∈ fiber G e k, loads (incidence G) w a =
      if k = 0 then vertexMass G w e.val.1 e.val.2.1
      else vertexMass G w e.val.2.2.1 e.val.2.2.2 := by
  unfold loads vertexMass
  have switch (f g : G.Copy → ℝ) :
      (if k = 0 then ∑ t, f t else ∑ t, g t) = ∑ t, if k = 0 then f t else g t := by
    by_cases h : k = 0 <;> simp [h]
  rw [sum_comm, switch]
  apply sum_congr rfl
  intro t _
  let b : G.Edge := ⟨(e.val.1,t.val e.val.1,e.val.2.2.1,t.val e.val.2.2.1),
    t.property _ _ (distinct G e)⟩
  have hz : ∀ a ∈ fiber G e k, a ≠ b → incidence G t a * w t = 0 := by
    intro a ha hab
    simp [fiber] at ha
    have hn : ¬ (t.val a.val.1 = a.val.2.1 ∧ t.val a.val.2.2.1 = a.val.2.2.2) := by
      intro h
      apply hab
      apply Subtype.ext
      simp only [b, Prod.ext_iff]
      grind
    simp [incidence, hn]
  by_cases hb : b ∈ fiber G e k
  · rw [sum_eq_single_of_mem b hb hz]
    fin_cases k <;> simp [fiber,b,incidence] at hb ⊢ <;> grind
  · rw [sum_eq_zero (fun a ha => hz a ha (by rintro rfl; contradiction))]
    fin_cases k <;> simp [fiber,b] at hb ⊢ <;> grind

public theorem margins_of_vertices (w : G.Copy → ℝ) (d : ℝ)
    (hr : ∀ e : G.Edge, vertexMass G w e.val.1 e.val.2.1 = ∑ _a ∈ fiber G e 0, d)
    (hc : ∀ e : G.Edge, vertexMass G w e.val.2.2.1 e.val.2.2.2 = ∑ _a ∈ fiber G e 1, d) :
    HasMargins (families G) (loads (incidence G) w) (fun _ => d) := by
  rintro ⟨e,k⟩
  change ∑ a ∈ fiber G e k, loads (incidence G) w a = ∑ _a ∈ fiber G e k, d
  have r := fiberLoad G w e 0 (by decide)
  rw [ite_eq_left rfl, hr] at r
  fin_cases k
  · exact r
  · simpa using (fiberLoad G w e 1 (by decide)).trans (by simp [hc])
  · have h : loads (incidence G) w (reverseEdge G e) = loads (incidence G) w e := by
      simp [loads, incidence, reverseEdge, and_comm]
    change ∑ a ∈ fiber G e 2, loads (incidence G) w a = ∑ _a ∈ fiber G e 2, d
    rw [fiberSwapSum, fiberSwapSum, h, r]
    ring

/-- It suffices to construct nonnegative clique measures with the right
vertex masses. Compactness requires no separate bound on their entries. -/
public theorem six_of_vertex_masses
    (build : ∀ m : G.Edge → ℝ, 0 ≤ m →
      HasMargins (families G) m (fun _ => 1/6) → ∀ j : Fin 6,
      ∃ w : G.Copy → ℝ, 0 ≤ w ∧
        (∀ e : G.Edge, vertexMass G w e.val.1 e.val.2.1 = ∑ _a ∈ fiber G e 0, (1/6 : ℝ)) ∧
        (∀ e : G.Edge, vertexMass G w e.val.2.2.1 e.val.2.2.2 = ∑ _a ∈ fiber G e 1, (1/6 : ℝ)) ∧
        ∀ e, loads (incidence G) w e ≤ allowance j (edgeLabel G e) +
          if j = edgeLabel G e then m e else 0) : SixInsertions G := by
  refine ⟨fun _ _ => ∑ _a : G.Edge, (1/6 : ℝ), ?_⟩
  intro m hm hf j
  obtain ⟨w,hw,hr,hc,cap⟩ := build m hm hf j
  refine ⟨w,⟨hw,?_⟩,margins_of_vertices G w _ hr hc,cap⟩
  intro t
  let e : G.Edge := ⟨(0,t.val 0,1,t.val 1),t.property 0 1 (by decide)⟩
  calc
    w t ≤ vertexMass G w 0 (t.val 0) := by
      have h := single_le_sum (s := univ)
        (f := fun a : G.Copy => if a.val 0 = t.val 0 then w a else 0)
        (fun a _ => by split; exact hw a; exact le_rfl) (mem_univ t)
      simpa [vertexMass] using h
    _ = ∑ _a ∈ fiber G e 0, (1/6 : ℝ) := hr e
    _ ≤ ∑ _a : G.Edge, (1/6 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by norm_num)

#print axioms coupling_symmetry
#print axioms margins_of_vertices
#print axioms six_of_vertex_masses
end
end Quadripartite
