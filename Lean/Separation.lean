module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace Quadripartite
open Finset
public noncomputable section
variable {E : Type} [Fintype E]

/-- An elementary finite-dimensional separation argument for a compact
family of attainable loads. Only closure under short segments is needed. -/
theorem attainable (S : Set (E → ℝ)) (hcomp : IsCompact S) (hne : S.Nonempty)
    (segment : ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun i => x i + t * (y i - x i)) ∈ S)
    (b : E → ℝ)
    (test : ∀ g : E → ℝ, ∃ y ∈ S, ∑ i, g i * (y i - b i) ≤ 0) :
    b ∈ S := by
  let L := fun x : E → ℝ => ∑ i, (x i-b i)^2
  have cont : Continuous L := by unfold L; fun_prop
  obtain ⟨x,hx,hmin⟩ := hcomp.exists_isMinOn hne cont.continuousOn
  by_contra hb
  have ne : x ≠ b := by intro h; exact hb (h ▸ hx)
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ b i := by
    by_contra! h
    exact ne (funext h)
  have pos : 0 < L x :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  obtain ⟨y,hy,hg⟩ := test (fun i => x i - b i)
  let D := ∑ j, (y j - x j)^2
  have hd : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨t,ht,hu⟩ := exists_between
    (lt_min (show (0:ℝ) < 1 by exact zero_lt_one)
      (div_pos pos (show 0 < D+1 by linarith)))
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp hu
  have step : t * (D+1) < L x := (lt_div_iff₀ (by linarith : 0 < D+1)).mp ht2
  have estimate : L (fun j => x j + t * (y j - x j)) =
      L x + t * (t * D + 2 * ((∑ j, (x j-b j)*(y j-b j)) - L x)) := by
    unfold L D
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have good : L x ≤ L (fun j => x j + t * (y j - x j)) :=
    hmin (segment x hx y hy t ht.le ht1.le)
  rw [estimate] at good
  exact (not_lt_of_ge ((le_add_iff_nonneg_right _).mp good))
    (mul_neg_of_pos_of_neg ht (by linarith))

#print axioms attainable
end
end Quadripartite
