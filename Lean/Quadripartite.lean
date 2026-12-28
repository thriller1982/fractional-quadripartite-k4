module
public import Init
@[expose] public section

namespace Quadripartite

abbrev Part := Fin 4
abbrev Tuple4 (n : Nat) := Part → Fin n

structure Graph (n : Nat) where
  adj : Part → Fin n → Part → Fin n → Bool
  symm : ∀ i x j y, adj i x j y = adj j y i x
  within : ∀ i x y, adj i x i y = false

variable {n : Nat}

def Graph.degree (G : Graph n) (i : Part) (x : Fin n) (j : Part) :=
  ((List.finRange n).filter (G.adj i x j)).length

def Graph.DenseBalanced (G : Graph n) : Prop :=
  ∀ i x, ∃ d : Nat, 9*n ≤ 10*d ∧ ∀ j, j ≠ i → G.degree i x j = d

def Graph.Clique (G : Graph n) (t : Tuple4 n) : Prop :=
  ∀ i j, i ≠ j → G.adj i (t i) j (t j) = true

-- A finite list permits repeated cliques. Their weights add.
def load {K : Type} [Zero K] [Add K] (L : List (Tuple4 n × K))
    (i : Part) (x : Fin n) (j : Part) (y : Fin n) : K :=
  (L.map fun p => if p.1 i = x ∧ p.1 j = y then p.2 else 0).sum

def Graph.Decomposes (G : Graph n) (K : Type) [Zero K] [One K] [Add K] [LE K] : Prop :=
  ∃ L : List (Tuple4 n × K),
    (∀ p ∈ L, G.Clique p.1 ∧ 0 ≤ p.2) ∧
    ∀ i x j y, G.adj i x j y = true → load L i x j y = 1

-- Proof target, not an axiom. Use real weights with Mathlib.
def Target (K : Type) [Zero K] [One K] [Add K] [LE K] : Prop :=
  ∀ n (G : Graph n), G.DenseBalanced → G.Decomposes K

open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

-- Costs scaled by 24. The summed vertex potential s may have either sign.
theorem sixCosts (a b c d e f s : R)
    (ha : 20*f + 25*(b+c+d+e) ≥ 20*s)
    (hb : 20*e + 25*(a+c+d+f) ≥ 20*s)
    (hc : 20*d + 25*(a+b+e+f) ≥ 20*s)
    (hd : 20*c + 25*(a+b+e+f) ≥ 20*s)
    (he : 20*b + 25*(a+c+d+f) ≥ 20*s)
    (hf : 20*a + 25*(b+c+d+e) ≥ 20*s) :
    a+b+c+d+e+f ≥ s := by grind

-- The three insertion costs, with their common factor absorbed into s.
theorem threeCosts (a b c u v w s : R)
    (ha : b+c ≥ u*s) (hb : a+c ≥ v*s) (hc : a+b ≥ w*s)
    (mass : u+v+w = 2) : a+b+c ≥ s := by
  have h : (u+v+w)*s = 2*s := by rw [mass]
  grind

-- Section 2. Masses in thousandths, rectangle integrals in millionths.
theorem capacityCut (x y I : R) (hxy : x ≤ y) (hy : y ≤ 1000)
    (deg : x*(y-220) ≤ I)
    (deficit : x*y-100*(x+y) ≤ I)
    (avg : 780 ≤ x → x*(y-218) ≤ I) :
    780*(x+y-1000) ≤ I := by
  by_cases h : x ≤ 780
  · have hp := OrderedRing.mul_nonneg (show 0 ≤ 780-x by grind)
        (show 0 ≤ 1000-y by grind)
    grind
  by_cases k : y-x ≤ 149
  · have hp := OrderedRing.mul_nonneg (show 0 ≤ 149-(y-x) by grind)
        (show 0 ≤ 149+(y-x) by grind)
    have sq : 0 ≤ (x+y-1760)^2 := OrderedRing.sq_nonneg
    grind
  · have hav := avg (by grind)
    have hp := OrderedRing.mul_nonneg (show 0 ≤ x-780 by grind)
        (show 0 ≤ y-x-149 by grind)
    have sq : 0 ≤ (2*x-1631)^2 := OrderedRing.sq_nonneg
    grind

#print axioms capacityCut
#print axioms sixCosts
#print axioms threeCosts
end Quadripartite
