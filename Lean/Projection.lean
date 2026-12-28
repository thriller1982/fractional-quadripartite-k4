module
public import Insertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Quadripartite
open Finset
public noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Interpret a link transport as a triple weight. The two uncontracted
pair projections are bounded pointwise. -/
theorem projectLink (p : X → ℝ) (q : Y → ℝ) (r : Z → ℝ)
    (M : X → Y → ℝ) (A : X → Z → ℝ) (B : Y → Z → ℝ)
    (v : (X × Y) → Z → ℝ) (t : ℝ)
    (hm : rows M = p) (hm' : cols M = q)
    (hrows : rows v = fun u => t * M u.1 u.2)
    (hcols : cols v = fun z => t * r z)
    (capA : ∀ x y z, v (x,y) z ≤ M x y*r z*A x z)
    (capB : ∀ x y z, v (x,y) z ≤ M x y*r z*B y z) :
    (∀ x y, ∑ z, v (x,y) z = t * M x y) ∧
    (∀ x z, ∑ y, v (x,y) z ≤ p x*r z*A x z) ∧
    (∀ y z, ∑ x, v (x,y) z ≤ q y*r z*B y z) ∧
    (∀ x, ∑ y, ∑ z, v (x,y) z = t * p x) ∧
    (∀ y, ∑ x, ∑ z, v (x,y) z = t * q y) ∧
    (∀ z, ∑ u, v u z = t * r z) := by
  have h (x : X) (y : Y) : ∑ z, v (x,y) z = t*M x y := congrFun hrows (x,y)
  refine ⟨h,?_,?_,?_,?_,fun z => congrFun hcols z⟩
  · intro x z
    rw [← hm, rows, sum_mul, sum_mul]
    exact sum_le_sum fun y _ => capA x y z
  · intro y z
    rw [← hm', cols, sum_mul, sum_mul]
    exact sum_le_sum fun x _ => capB x y z
  · intro x
    simp_rw [h]
    rw [← hm, rows, mul_sum]
  · intro y
    simp_rw [h]
    rw [← hm', cols, mul_sum]

/-- Normalize a link to a smaller required mass while preserving the caps. -/
theorem shrinkLink (M : X → ℝ) (r : Y → ℝ) (U v : X → Y → ℝ)
    (s t : ℝ) (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hv : 0 ≤ v) (cap : v ≤ U) (hr : rows v = fun x => t*M x)
    (hc : cols v = fun y => t*r y) :
    ∃ w : X → Y → ℝ, (0 ≤ w ∧ w ≤ U) ∧ rows w = (fun x => s*M x) ∧
      cols w = (fun y => s*r y) := by
  have h0 := div_nonneg hs ht.le
  have h1 := (div_le_one ht).mpr hst
  refine ⟨fun x y => s/t*v x y, ⟨fun x y => mul_nonneg h0 (hv x y),
    fun x y => (mul_le_of_le_one_left (show 0 ≤ v x y from hv x y) h1).trans (cap x y)⟩,?_,?_⟩
  · funext x
    change ∑ y, s/t*v x y = s*M x
    rw [← mul_sum, show ∑ y, v x y = t*M x from congrFun hr x,
      ← mul_assoc, div_mul_cancel₀ _ ht.ne']
  · funext y
    change ∑ x, s/t*v x y = s*r y
    rw [← mul_sum, show ∑ x, v x y = t*r y from congrFun hc y,
      ← mul_assoc, div_mul_cancel₀ _ ht.ne']

#print axioms projectLink
#print axioms shrinkLink

-- Three normalized shares, chosen separately so each link can be
-- shrunk without exceeding either of its two projection budgets.
theorem shareBounds :
    (29/100 : ℝ) + 71/200 + 71/200 = 1 ∧
    2*(78/100 : ℝ)*(29/100) ≤ 453/1000 ∧
    2*(78/100 : ℝ)*(71/200) ≤ (78/90)*(64/100) := by
  constructor
  · ring
  constructor <;> linarith

#print axioms shareBounds
end
end Quadripartite
