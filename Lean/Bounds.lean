module
public import Init
public section
namespace Quadripartite
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
set_option maxHeartbeats 1800000

-- All densities are in thousandths. L is D times the positive-part loss.
theorem capSlack (D m b L : R) (hd : 900 ≤ D)
    (hm : 900 ≤ m) (hm' : m ≤ 1000) (hb : 900 ≤ b) (hb' : b ≤ 1000)
    (hl : L = 0 ∨ L*(m*b) = 1000*D*(m*b-975*D)) :
    2*L ≤ 90000-(1000-m)*m+2*(90000-(1000-b)*b) := by
  have aux : L ≤ 400*(m-900)+800*(b-900) := by
    rcases hl with h|h
    · grind
    have hm0 : 0 < m := by grind
    have hb0 : 0 < b := by grind
    have pos := OrderedRing.mul_pos hm0 hb0
    have hmb : m*b ≤ 1000000 := by
      have := OrderedRing.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ 1000-b by grind)
      grind
    have hD := OrderedRing.mul_nonneg (show 0 ≤ D-900 by grind)
      (show 0 ≤ 975*(D+900)-m*b by grind)
    have hprod : m*b*(3000-m-b) ≤ 1000000000 := by
      have := OrderedRing.mul_nonneg (show 0 ≤ 1000-m by grind) (show 0 ≤ 1000-b by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ m by grind)
        (show 0 ≤ (1000-b)^2 from OrderedRing.sq_nonneg)
      have := OrderedRing.mul_nonneg (show 0 ≤ b by grind)
        (show 0 ≤ (1000-m)^2 from OrderedRing.sq_nonneg)
      grind
    have hbase : L*(m*b) ≤ 900000*(m*b)-789750000000 := by grind
    have hlin : 4000*L ≤ 3600000000-3159*(3000-m-b)*1000 := by
      apply Classical.byContradiction
      intro hbad
      have := OrderedRing.mul_pos (show 0 < 4000*L-(3600000000-3159*(3000-m-b)*1000) by grind) pos
      grind
    grind
  have := (OrderedRing.sq_nonneg (a := m-900))
  have := (OrderedRing.sq_nonneg (a := b-900))
  grind

#print axioms capSlack
end Quadripartite
