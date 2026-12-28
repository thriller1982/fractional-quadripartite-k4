module

public import Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

namespace Quadripartite
open Finset
@[expose] public section
noncomputable section
variable {E : Type} [Fintype E]

/-- Avoid the transportation potentials. T is the compact family of scaled
pair couplings. For a simultaneous choice m the construction must realize
b + m - m' with another allowable choice m'. -/
theorem repair (S T : Set (E → ℝ)) (compactS : IsCompact S)
    (compactT : IsCompact T) (existsT : T.Nonempty)
    (segment : ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun i => x i + t * (y i - x i)) ∈ S)
    (b : E → ℝ)
    (construct : ∀ m ∈ T, ∃ y ∈ S, ∃ m' ∈ T, ∀ i, y i - b i = m i - m' i) :
    b ∈ S := by
  obtain ⟨m,hm⟩ := existsT
  obtain ⟨y,hy,_⟩ := construct m hm
  apply attainable S compactS ⟨y,hy⟩ segment b
  intro g
  let cost := fun x : E → ℝ => ∑ i, g i * x i
  have cont : Continuous cost := by unfold cost; fun_prop
  obtain ⟨p,hp,hmin⟩ := compactT.exists_isMinOn ⟨m,hm⟩ cont.continuousOn
  obtain ⟨z,hz,q,hq,eq⟩ := construct p hp
  refine ⟨z,hz,?_⟩
  simp_rw [eq, mul_sub, sum_sub_distrib]
  exact sub_nonpos.mpr (hmin hq)

/-- Attainable loads of a finite nonnegative incidence table. -/
def loads {T : Type} [Fintype T] (A : T → E → ℝ) (w : T → ℝ) (i : E) :=
  ∑ t, A t i * w t

theorem realize {T : Type} [Fintype T] (A : T → E → ℝ) (U : T → ℝ)
    (K : Set (E → ℝ)) (hk : IsCompact K) (hne : K.Nonempty) (b : E → ℝ)
    (construct : ∀ m ∈ K, ∃ w ∈ Set.Icc (0 : T → ℝ) U, ∃ m' ∈ K,
      ∀ i, loads A w i - b i = m i - m' i) :
    ∃ w ∈ Set.Icc (0 : T → ℝ) U, loads A w = b := by
  let S := loads A '' (Set.Icc (0 : T → ℝ) U)
  have hc : Continuous (loads A) := by unfold loads; fun_prop
  have compact : IsCompact S := isCompact_Icc.image hc
  change b ∈ S
  apply repair S K compact hk hne
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t ht ht'
    refine ⟨fun j => x j + t*(y j-x j), ?_, ?_⟩
    · constructor
      · intro j
        change 0 ≤ x j + t*(y j-x j)
        nlinarith [mul_nonneg ht (show 0 ≤ y j from hy.1 j),
          mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ x j from hx.1 j)]
      · intro j
        change x j + t*(y j-x j) ≤ U j
        nlinarith [mul_nonneg ht (sub_nonneg.mpr (hy.2 j)),
          mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (hx.2 j))]
    · funext i
      simp only [loads, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
  · intro m hm
    obtain ⟨w,hw,p,hp,h⟩ := construct m hm
    exact ⟨_,⟨w,hw,rfl⟩,p,hp,h⟩

#print axioms realize
end
end
end Quadripartite
