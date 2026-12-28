module
public import Init
public section
namespace Quadripartite
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
set_option maxHeartbeats 2000000

-- Section 3, masses in thousandths. C is scaled by 10^9.
theorem squareLower (s e m n C : R)
    (he : 0 ≤ e) (he' : e ≤ 100) (hn : n ≤ e-m) (hm : m ≤ e)
    (hc : C = (1000-e)*(s-800)^2+e*s*(s-220)
          +1000*m*(1220-2*s-e)+1000*m^2) :
    74000*e + 342000*n ≤ C := by
  have h1 := OrderedRing.mul_nonneg he (show 0 ≤ 100-e by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ e-m by grind) (show 0 ≤ 100-e by grind)
  have hs : 0 ≤ (100*s-80000+69*e-100*m)^2 := OrderedRing.sq_nonneg
  grind

theorem linkRemainder (v e t C B : R)
    (hv : 0 ≤ v) (hv' : v ≤ 212) (ht : 0 ≤ t) (ht' : 2*t ≤ e)
    (he : e ≤ 100) (hc : 74000*e + 342000*t ≤ C)
    (hb : 0 ≤ B) (hb' : 310000*v-900000*t ≤ B) :
    1000*v^2 ≤ C+B := by
  by_cases h : v ≤ 168
  · have := OrderedRing.mul_nonneg hv (show 0 ≤ 168-v by grind)
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ v-168 by grind) (show 0 ≤ 212-v by grind)
    grind

#print axioms squareLower
#print axioms linkRemainder



theorem linkCombine (a e n z C Q : R)
    (he : 0 ≤ e) (he' : e ≤ 100) (ha : 0 ≤ a) (ha' : a ≤ 212)
    (hn : 2*n ≤ e) (hn' : -2*n ≤ e) (hz : z = a-n)
    (c1 : 74000*e + 342000*n ≤ C) (c2 : 74000*e - 342000*n ≤ C)
    (p : C - 1000*z^2 + ((320000-100*e)*z-900*(1000-e)*n) ≤ Q)
    (q : C - 1000*z^2 - ((320000-100*e)*z-900*(1000-e)*n) ≤ Q) :
    0 ≤ Q := by
  by_cases h : z ≤ 0
  · have := OrderedRing.mul_nonneg (show 0 ≤ -z by grind) (show 0 ≤ 310+z by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ -z by grind) (show 0 ≤ 100-e by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ n by grind) (show 0 ≤ 1000-e by grind)
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ z by grind) (show 0 ≤ 100-e by grind)
  by_cases k : n ≤ 0
  · have := OrderedRing.mul_nonneg (show 0 ≤ -n by grind) (show 0 ≤ 1000-e by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ z by grind) (show 0 ≤ 310-z by grind)
    grind
  have := OrderedRing.mul_nonneg he (show 0 ≤ n by grind)
  have H := linkRemainder z e n C (Q-C+1000*z^2) (by grind) (by grind)
    (by grind) hn he' c1 (by grind) (by grind)
  grind
#print axioms linkCombine



-- In these coordinates x=s-a, y=s+a, F=m-n, J=m+n.
-- I is 10^9 times (1-e_original) times the rectangle integral.
theorem largeLinkCut (s a m n e I : R)
    (he : 0 ≤ e) (he' : e ≤ 100)
    (hx : 576 ≤ s-a) (hy : s+a ≤ 1000) (ha : 0 ≤ a)
    (hF : 0 ≤ m-n) (hF' : m-n ≤ e) (hJ : 0 ≤ m+n) (hJ' : m+n ≤ e)
    (p : 900*(s-a)*(1000-e)-1000*(s-a-(m-n))*(1220-(s+a)-e+(m+n)) ≤ I)
    (q : 900*(s+a)*(1000-e)-1000*(s+a-(m+n))*(1220-(s-a)-e+(m-n)) ≤ I) :
    640*(2*s-1000)*(1000-e) ≤ I := by
  let C := (1000-e)*(s-800)^2+e*s*(s-220)+1000*m*(1220-2*s-e)+1000*m^2
  have c1 := squareLower s e m n C he he' (by grind) (by grind) rfl
  have c2 := squareLower s e m (-n) C he he' (by grind) (by grind) rfl
  have h := linkCombine a e n (a-n) C (I-640*(2*s-1000)*(1000-e)) he he' ha
    (by grind) (by grind) (by grind) rfl c1 (by grind)
    (by unfold C; grind) (by unfold C; grind)
  grind

theorem smallLinkCut (x y e I : R) (hx : 0 ≤ x) (hx' : x ≤ 576)
    (hy : y ≤ 1000) (he : e ≤ 100)
    (h : 900*x*(1000-e)-1000*x*(1220-y) ≤ I) :
    640*(x+y-1000)*(1000-e) ≤ I := by
  have := OrderedRing.mul_nonneg hx (show 0 ≤ 100-e by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1000-y by grind)
      (show 0 ≤ 640*(1000-e)-1000*x by grind)
  grind
#print axioms largeLinkCut
#print axioms smallLinkCut
end Quadripartite
