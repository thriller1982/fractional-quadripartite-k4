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


-- In the following inequalities H is in thousandths and the
-- unnormalised integral is in millionths.
theorem columnDeficit (H loss : R)
    (piece : (H ≤ 10 ∧ loss ≤ 180000+2000*H) ∨
      (10 ≤ H ∧ (loss ≤ 200000 ∨
        3*loss ≤ 600000+(1500-65*H)*(H-10)))) :
    loss ≤ 220*(900+H) := by
  have sq := OrderedRing.sq_nonneg (a := 130*H-1490)
  grind

theorem averageDeficit (H loss : R)
    (piece : (0 ≤ H ∧ H ≤ 25 ∧ loss ≤ 180000+785*H) ∨
      (25 ≤ H ∧ loss ≤ 200000)) :
    loss ≤ 218*(900+H) := by grind

theorem rowFloor (H I : R)
    (first : 720000 ≤ I)
    (second : 20 ≤ H → 720000+950*(H-20) ≤ I) :
    782*(900+H) ≤ I := by grind

-- L(.56) exceeds .453, already sufficient with two insertions
-- of .64 * .78 / .90. This avoids a square root.
theorem insertionCut (x y : R) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1000) :
    453*(x+y-1000) ≤ x*(y-440) := by
  by_cases h₁ : 453 ≤ x
  · have := OrderedRing.mul_nonneg (show 0 ≤ x-453 by grind) (show 0 ≤ y-x by grind)
    have := OrderedRing.sq_nonneg (a := x-673)
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ 453-x by grind) (show 0 ≤ 1000-y by grind)

    grind

#print axioms columnDeficit
#print axioms averageDeficit
#print axioms rowFloor
#print axioms insertionCut
end Quadripartite
